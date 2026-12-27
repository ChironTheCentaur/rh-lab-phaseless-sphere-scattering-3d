# 3D Phaseless Inverse Scattering from One Sphere and a Spherical Patch (Lean 4.36.0)

Standalone, axiom-clean, 110-module Lean 4.36.0 + Mathlib formalization establishing **global uniqueness for 3D phaseless inverse scattering at a single fixed wavenumber `k > 0`** using only total-field intensities `‖u(x, θ)‖²` on **one exterior sphere `‖x‖ = R_s > 3ρ`** — and even on an **arbitrary nonempty open patch** of that sphere — with incident plane waves alone and **no reference waves** (refining Novikov 2015, *Bull. Sci. Math.* 139(8), Theorem 2.3):

1. **`phaseless_sphere_uniqueness_3d` (Theorem B):** Non-resonant contrasts `η₁, η₂ ∈ L^∞(X)` (`X ⊆ closedBall 0 ρ`) with identical total-field intensities `‖u(x, θ)‖²` on one sphere `‖x‖ = R_s > 3ρ` for all unit incident directions `θ ∈ S²` at one `k > 0` satisfy `η₁ = η₂`.
2. **`phaseless_patch_uniqueness_3d` (Patch Theorem B):** The same global uniqueness holds when intensities are recorded only on a nonempty open patch `U ∩ {‖x‖ = R_s}` of the sphere.
3. **`phaseless_three_ball_separation_3d`:** Three-ball source separation lemma — if `s₁ + s₂ + s₃` radiates zero far field on `S²` and ball 1 is disjoint from balls 2 and 3 (collinear centers), then `s₁` alone radiates zero far field.
4. **`phaseless_separation_overlap_counterexample_3d`:** Sharp counterexample showing disjointness cannot be dropped.
5. **`phaseless_patch_and_separation_nonvacuity_3d`:** Strong non-vacuity — constructs a nonzero non-resonant contrast on the unit ball with a proper open patch `U ≠ univ` (for Theorems 1–2) and three nonzero non-radiating sources in disjoint collinear balls (for Theorem 3).

> Zero `sorry`, zero `native_decide`, strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
