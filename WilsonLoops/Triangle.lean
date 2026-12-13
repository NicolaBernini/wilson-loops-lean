module

public import WilsonLoops.Gauge
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact SU(2) triangle

The first two bonds are i times the Pauli X and Y matrices, respectively.
The closing bond is the identity. The loop is diagonal with entries
(-i, i); it is not scalar and does not commute with the first bond.
This is an algebraic example, not a result about spin polarization.
-/

@[expose] public section

namespace WilsonLoops

open scoped Matrix
open Matrix

/-- Spin rotations in two complex dimensions. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- i times Pauli X. -/
noncomputable def xMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

/-- i times Pauli Y. -/
def yMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- The diagonal loop matrix for the example. -/
noncomputable def loopMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I, 0; 0, Complex.I]

theorem x_mem : xMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  · simp [xMatrix, Matrix.det_fin_two, Complex.I_mul_I]

theorem y_mem : yMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [yMatrix, Matrix.det_fin_two]

/-- First bond of the triangle. -/
noncomputable def x : SU2 := ⟨xMatrix, x_mem⟩

/-- Second bond of the triangle. -/
noncomputable def y : SU2 := ⟨yMatrix, y_mem⟩

theorem example_loop :
    ((x * y * (1 : SU2)).val : Matrix (Fin 2) (Fin 2) ℂ) = loopMatrix := by
  rw [mul_one]
  change xMatrix * yMatrix = loopMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xMatrix, yMatrix, loopMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem example_noncentral : ¬ IsCentral (x * y * (1 : SU2)) := by
  intro hc
  have h := congrArg Subtype.val (hc x)
  change (x * y * (1 : SU2)).val * xMatrix =
    xMatrix * (x * y * (1 : SU2)).val at h
  rw [example_loop] at h
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
  have er := congrArg Complex.re e
  norm_num [xMatrix, loopMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] at er

/-- No local spin bases make all three links central in this example. -/
theorem example_obstruction (a b c : SU2) :
    ¬ (IsCentral (changeBasis a x b) ∧ IsCentral (changeBasis b y c) ∧
      IsCentral (changeBasis c (1 : SU2) a)) :=
  triangle_obstruction x y 1 example_noncentral a b c

private theorem central_of_scalar (u : SU2)
    (hu : ∃ z : ℂ, u.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    IsCentral u := by
  obtain ⟨z, hz⟩ := hu
  intro v
  apply Subtype.ext
  change u.val * v.val = v.val * u.val
  rw [hz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- At least one bond remains nonscalar in any choice of local spin bases. -/
theorem example_no_scalar_gauge (a b c : SU2) :
    ¬ ((∃ z : ℂ, (changeBasis a x b).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
       (∃ z : ℂ, (changeBasis b y c).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
       (∃ z : ℂ, (changeBasis c (1 : SU2) a).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rintro ⟨h₁, h₂, h₃⟩
  exact example_obstruction a b c
    ⟨central_of_scalar _ h₁, central_of_scalar _ h₂, central_of_scalar _ h₃⟩

end WilsonLoops
