module

public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Group

/-!
# Gauge changes on an open chain and on a triangle

The orientation is from the first site to the second. A site change
of basis acts on a link by inverse multiplication at its source.
The statements are group identities, so in particular they apply to
the spin rotations in Celada et al., DOI: 10.1021/acs.jpclett.6c00585.
-/

@[expose] public section

namespace WilsonLoops

variable {G : Type*} [Group G]

/-- Express an oriented link in the new source and target bases. -/
def changeBasis (source link target : G) : G := source⁻¹ * link * target

private def chainFrame (u : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => (u n)⁻¹ * chainFrame u n

/-- Site bases on an open chain with only nearest-neighbor bonds.
The statement holds simultaneously at every bond, hence for any finite prefix. -/
theorem open_chain (u : ℕ → G) :
    ∃ w : ℕ → G, w 0 = 1 ∧ ∀ n, changeBasis (w n) (u n) (w (n + 1)) = 1 := by
  refine ⟨chainFrame u, rfl, ?_⟩
  intro n
  show (chainFrame u n)⁻¹ * u n * ((u n)⁻¹ * chainFrame u n) = 1
  group

/-- The finite-chain form: N bonds connect N + 1 consecutively numbered sites. -/
theorem finite_open_chain {N : ℕ} (u : Fin N → G) :
    ∃ w : Fin (N + 1) → G, w 0 = 1 ∧
      ∀ j : Fin N, changeBasis (w j.castSucc) (u j) (w j.succ) = 1 := by
  let extLink (n : ℕ) : G := if h : n < N then u ⟨n, h⟩ else 1
  obtain ⟨w, h₀, hw⟩ := open_chain extLink
  refine ⟨fun j => w j.val, h₀, ?_⟩
  intro j
  simpa [extLink, j.isLt] using hw j.val

/-- An ordered triangle loop transforms by conjugation at its base vertex. -/
theorem triangle_changeBasis (a b c u v w : G) :
    changeBasis a u b * changeBasis b v c * changeBasis c w a =
      a⁻¹ * (u * v * w) * a := by
  unfold changeBasis
  group

/-- An element is central if it commutes with every element of the group. -/
def IsCentral (u : G) : Prop := ∀ v : G, u * v = v * u

private theorem central_mul {u v : G} (hu : IsCentral u) (hv : IsCentral v) :
    IsCentral (u * v) := by
  intro z
  rw [mul_assoc, hv z, ← mul_assoc, hu z, mul_assoc]

private theorem central_of_conjugate {a u : G} (h : IsCentral (a⁻¹ * u * a)) :
    IsCentral u := by
  intro z
  have he := congrArg (fun x : G => a * x * a⁻¹) (h (a⁻¹ * z * a))
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
    mul_inv_cancel_right, inv_mul_cancel_right, mul_inv_cancel, mul_one] using he

/-- A noncentral loop prevents making all three links central by site rotations.
Scalar spin matrices are central, so this also obstructs making every bond spin-independent. -/
theorem triangle_obstruction (u v w : G) (h : ¬ IsCentral (u * v * w))
    (a b c : G) :
    ¬ (IsCentral (changeBasis a u b) ∧ IsCentral (changeBasis b v c) ∧
      IsCentral (changeBasis c w a)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hc := central_mul (central_mul h₁ h₂) h₃
  rw [triangle_changeBasis] at hc
  exact h (central_of_conjugate hc)

end WilsonLoops
