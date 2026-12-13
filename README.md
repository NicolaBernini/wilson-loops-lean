# Wilson loops in Lean

A small Lean 4 formalization of the link algebra used in L. Celada,
D. K. A. Phan Huu, A. Chiesa, P. Santini, L. Griguolo, and S. Carretta,
[*Wilson Loop as a Tool to Investigate Chirality-Induced Spin Selectivity:
Role of Vibrations and Multiple Channels*](https://doi.org/10.1021/acs.jpclett.6c00585),
J. Phys. Chem. Lett. **17** (2026), 5629–5638, especially the Wilson-loop
definition (Eq. 1) and the site-dependent spin basis changes.

- **Open chain** ([`Gauge.lean`](WilsonLoops/Gauge.lean)). With nearest-neighbor
  links only, choose site frames recursively: `W₀ = 1` and
  `Wⱼ₊₁ = Uⱼ⁻¹ Wⱼ`. Every transformed link `Wⱼ⁻¹ Uⱼ Wⱼ₊₁` is then the
  identity. Lean proves the statement both on a ℕ-indexed chain and on a
  finite chain with N bonds and N + 1 sites.
- **Closed triangle** ([`Triangle.lean`](WilsonLoops/Triangle.lean)).
  The three-link product transforms by conjugation at its base vertex;
  the untraced matrix itself is not invariant under arbitrary basis changes.
  The formal witness uses the SU(2) links `iσₓ`, `iσᵧ`, and `I`, with
  loop product `diag(−i, i)`. Lean checks that the loop is noncentral
  (it does not commute with the first bond). No local SU(2) bases can make
  all three links central. In particular, they cannot all become scalar spin
  matrices, since scalars commute with every spin rotation.

The triangle is an illustrative exact example, not a reconstruction of a
particular molecule or a proof of spin polarization. This repository does
not model electron transport, vibrations, leads, or the full Hamiltonian.

## Reproduce

With the pinned Lean and Mathlib versions:

```sh
mapfile -t imports < <(awk '/^(public )?import Mathlib\./ {print $NF}' WilsonLoops/*.lean)
lake exe cache get "${imports[@]}"
lake build
lake env lean Checks.lean
```

The CI workflow fetches caches for all direct Mathlib imports before building.
`Checks.lean` prints the axioms of the main results. This pilot was developed
with AI assistance and is intended for review.
