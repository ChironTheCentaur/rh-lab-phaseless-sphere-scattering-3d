/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

namespace PhaselessSphereScattering3DChallenge

/-- Three-dimensional Euclidean space `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- Bounded measurable wavefields / contrasts `L^∞(X)` on a scatterer region `X ⊆ ℝ³`. -/
abbrev LInfR3 (X : Set R3) := Lp ℂ ∞ ((volume : Measure R3).restrict X)
/-- Outgoing 3D Helmholtz fundamental solution `G_k(z) = e^{i k ‖z‖} / (4π ‖z‖)`. -/
def helmholtzGreen3D (k : ℝ) (z : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)
/-- Incident unit-amplitude plane wave `e^{i k ⟨x, θ⟩}`. -/
def planeWaveFun (k : ℝ) (θ x : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))
/-- Raw Lippmann–Schwinger volume integral `k² ∫_X G_k(x - y) η(y) u(y) dy`. -/
def lsIntegral (k : ℝ) (X : Set R3) (η u : LInfR3 X) (x : R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) * ((η : R3 → ℂ) y * (u : R3 → ℂ) y)
/-- Predicate characterizing `T : L^∞(X) →L[ℂ] L^∞(X)` as the Lippmann–Schwinger volume operator
for contrast `η` at wavenumber `k`. -/
def IsLSOp (k : ℝ) (X : Set R3) (η : LInfR3 X) (T : LInfR3 X →L[ℂ] LInfR3 X) : Prop :=
  ∀ u : LInfR3 X, (T u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] lsIntegral k X η u
/-- Predicate that `u ∈ L^∞(X)` solves the Lippmann–Schwinger equation `(I - T) u = e^{i k ⟨·, θ⟩}`
on `X`. -/
def IsTotalField (k : ℝ) (X : Set R3) (T : LInfR3 X →L[ℂ] LInfR3 X) (θ : R3) (u : LInfR3 X) : Prop :=
  ((u - T u : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] planeWaveFun k θ
/-- Total wavefield `u(x, θ) = e^{i k ⟨x, θ⟩} + k² ∫_X G_k(x - y) η(y) u_θ(y) dy` evaluated at
any exterior observation point `x ∈ ℝ³`. -/
def totalWaveAt (k : ℝ) (X : Set R3) (η u : LInfR3 X) (θ x : R3) : ℂ :=
  planeWaveFun k θ x + lsIntegral k X η u x
/-- Far-field Fourier restriction `∫_{ℝ³} e^{-i k ⟨y, ω⟩} s(y) dy` of a compactly supported source
`s` in observation direction `ω`. -/
def farFieldInt (k : ℝ) (s : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y

/-- **Theorem 1 (Theorem B — Phaseless 3D Inverse Scattering from One Sphere without Reference
Waves):** Let `k > 0`, `ρ > 0`, `X ⊆ closedBall 0 ρ` measurable, and `η₁, η₂ ∈ L^∞(X)` be two
non-resonant contrasts (their Lippmann–Schwinger operators `T₁, T₂` satisfy `IsUnit (1 - T_j)`).
If the total-field intensities `‖u_j(x, θ)‖²` agree at every point `x` of one sphere
`‖x‖ = R_s > 3 ρ` and every unit incident plane-wave direction `θ ∈ S²` (with no reference wave),
then `η₁ = η₂`. -/
theorem phaseless_sphere_uniqueness_3d
    {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η₁ η₂ : LInfR3 X)
    (T₁ T₂ : LInfR3 X →L[ℂ] LInfR3 X) (hT₁ : IsLSOp k X η₁ T₁) (hT₂ : IsLSOp k X η₂ T₂)
    (hU₁ : IsUnit (1 - T₁)) (hU₂ : IsUnit (1 - T₂))
    (u₁ u₂ : R3 → LInfR3 X)
    (hu₁ : ∀ θ : R3, ‖θ‖ = 1 → IsTotalField k X T₁ θ (u₁ θ))
    (hu₂ : ∀ θ : R3, ‖θ‖ = 1 → IsTotalField k X T₂ θ (u₂ θ))
    {Rs : ℝ} (hRs : 3 * ρ < Rs)
    (hint : ∀ x θ : R3, ‖x‖ = Rs → ‖θ‖ = 1 →
      ‖totalWaveAt k X η₁ (u₁ θ) θ x‖ ^ 2 = ‖totalWaveAt k X η₂ (u₂ θ) θ x‖ ^ 2) :
    η₁ = η₂ := by
  sorry

/-- **Theorem 2 (Patch Theorem B — Phaseless 3D Inverse Scattering from an Open Patch of One
Sphere):** Under the same hypotheses as Theorem 1, total-field intensities `‖u_j(x, θ)‖²` recorded
only on a nonempty open patch `U ∩ {‖x‖ = R_s}` of the sphere `‖x‖ = R_s > 3 ρ` (for all unit
incident directions `θ ∈ S²`, at one `k > 0`, with no reference wave) uniquely determine `η`. -/
theorem phaseless_patch_uniqueness_3d
    {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η₁ η₂ : LInfR3 X)
    (T₁ T₂ : LInfR3 X →L[ℂ] LInfR3 X) (hT₁ : IsLSOp k X η₁ T₁) (hT₂ : IsLSOp k X η₂ T₂)
    (hU₁ : IsUnit (1 - T₁)) (hU₂ : IsUnit (1 - T₂))
    (u₁ u₂ : R3 → LInfR3 X)
    (hu₁ : ∀ θ : R3, ‖θ‖ = 1 → IsTotalField k X T₁ θ (u₁ θ))
    (hu₂ : ∀ θ : R3, ‖θ‖ = 1 → IsTotalField k X T₂ θ (u₂ θ))
    {Rs : ℝ} (hRs : 3 * ρ < Rs) {U : Set R3} (hUopen : IsOpen U) (hUmeet : ∃ x ∈ U, ‖x‖ = Rs)
    (hint : ∀ x θ : R3, x ∈ U → ‖x‖ = Rs → ‖θ‖ = 1 →
      ‖totalWaveAt k X η₁ (u₁ θ) θ x‖ ^ 2 = ‖totalWaveAt k X η₂ (u₂ θ) θ x‖ ^ 2) :
    η₁ = η₂ := by
  sorry

/-- **Theorem 3 (Three-Ball Source Separation Lemma):** Let `s₁, s₂, s₃ ∈ L¹(ℝ³) ∩ L²(ℝ³)` vanish
outside closed balls `closedBall c_j r_j` with collinear centers `c₃ - c₁ = t • (c₂ - c₁)` and
ball 1 disjoint from balls 2 and 3 (`r₁ + r₂ < ‖c₁ - c₂‖` and `r₁ + r₃ < ‖c₁ - c₃‖`; balls 2 and 3
may overlap). If the far field of `s₁ + s₂ + s₃` vanishes on `S²` at one `k > 0`, then the far
field of `s₁` alone vanishes on `S²`. -/
theorem phaseless_three_ball_separation_3d
    (k : ℝ) (s₁ s₂ s₃ : R3 → ℂ) (c₁ c₂ c₃ : R3) (r₁ r₂ r₃ t : ℝ) (hk : 0 < k)
    (hi₁ : Integrable s₁) (hi₂ : Integrable s₂) (hi₃ : Integrable s₃)
    (hL₁ : MemLp s₁ 2) (hL₂ : MemLp s₂ 2) (hL₃ : MemLp s₃ 2)
    (hs₁ : ∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0)
    (hs₂ : ∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0)
    (hs₃ : ∀ y : R3, r₃ < ‖y - c₃‖ → s₃ y = 0)
    (h12 : r₁ + r₂ < ‖c₁ - c₂‖) (h13 : r₁ + r₃ < ‖c₁ - c₃‖) (hcol : c₃ - c₁ = t • (c₂ - c₁))
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂ + s₃) ω = 0) :
    ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0 := by
  sorry

/-- **Theorem 4 (Sharp Disjointness Obstruction):** Without the disjoint-balls hypothesis
`r₁ + r₂ < ‖c₁ - c₂‖`, two-ball source separation fails at every wavenumber `k ∈ ℝ`. -/
theorem phaseless_separation_overlap_counterexample_3d (k : ℝ) :
    ¬ ∀ (s₁ s₂ : R3 → ℂ) (c₁ c₂ : R3) (r₁ r₂ : ℝ),
      Integrable s₁ → Integrable s₂ → MemLp s₁ 2 → MemLp s₂ 2 →
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) → (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) →
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂) ω = 0) →
      ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0 := by
  sorry

/-- **Theorem 5 (Strong Non-Vacuity for Patch Uniqueness and Three-Ball Separation):** At every
wavenumber `k > 0`, (i) there exists a nonzero non-resonant contrast `η ≠ 0` on a bounded
measurable set `X ⊆ closedBall 0 ρ`, its Lippmann–Schwinger operator `T`, total field `u`, sphere
radius `R_s > 3 ρ`, and proper open patch `U ≠ univ` meeting `{‖x‖ = R_s}` satisfying all
hypotheses of Theorems 1 and 2; and (ii) there exist three nonzero sources in disjoint collinear
balls satisfying all hypotheses of Theorem 3. -/
theorem phaseless_patch_and_separation_nonvacuity_3d {k : ℝ} (hk : 0 < k) :
    (∃ (X : Set R3) (_ : MeasurableSet X) (ρ : ℝ) (_ : 0 < ρ)
      (_ : X ⊆ closedBall (0 : R3) ρ) (η : LInfR3 X) (T : LInfR3 X →L[ℂ] LInfR3 X)
      (u : R3 → LInfR3 X) (Rs : ℝ) (U : Set R3),
      η ≠ 0 ∧ IsLSOp k X η T ∧ IsUnit (1 - T) ∧
      (∀ θ : R3, ‖θ‖ = 1 → IsTotalField k X T θ (u θ)) ∧
      3 * ρ < Rs ∧ IsOpen U ∧ (∃ x ∈ U, ‖x‖ = Rs) ∧ U ≠ Set.univ) ∧
    (∃ (s₁ s₂ s₃ : R3 → ℂ) (c₁ c₂ c₃ : R3) (r₁ r₂ r₃ t : ℝ),
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      Integrable s₁ ∧ Integrable s₂ ∧ Integrable s₃ ∧
      MemLp s₁ 2 ∧ MemLp s₂ 2 ∧ MemLp s₃ 2 ∧
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) ∧
      (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) ∧
      (∀ y : R3, r₃ < ‖y - c₃‖ → s₃ y = 0) ∧
      r₁ + r₂ < ‖c₁ - c₂‖ ∧ r₁ + r₃ < ‖c₁ - c₃‖ ∧ c₃ - c₁ = t • (c₂ - c₁) ∧
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂ + s₃) ω = 0)) := by
  sorry

end PhaselessSphereScattering3DChallenge
