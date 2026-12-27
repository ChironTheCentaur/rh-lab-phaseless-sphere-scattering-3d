/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.PhaselessSphereTheoremB3D
import MathlibExt.Analysis.Scattering.PhaselessPatchTheorem3D
import MathlibExt.Analysis.Scattering.PhaselessSeparation3Ball3D
import MathlibExt.Analysis.Scattering.PhaselessSeparation3D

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

private lemma lsIntegral_eq_helmholtzVolumeRaw (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ)
    (η u : LInfR3 X) (x : R3) :
    lsIntegral k X η u x =
      MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeRaw k
        (MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2 hX hρ hXsub η)
        u x := by
  unfold lsIntegral MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeRaw
  congr 1
  apply MeasureTheory.setIntegral_congr_ae hX
  filter_upwards [MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.contrastExtL2_coeFn
    hX hρ hXsub η] with y hy hyX
  rw [MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2_coe, hy]
  simp only [MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.contrastExt,
    Set.indicator_of_mem hyX]
  rfl

private lemma isLSOp_eq_helmholtzVolumeBilin (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ)
    (η : LInfR3 X) {T : LInfR3 X →L[ℂ] LInfR3 X} (hT : IsLSOp k X η T) :
    T = MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeBilin k hX hρ hXsub
      (MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2 hX hρ hXsub η) := by
  ext1 u
  apply MeasureTheory.Lp.ext
  rw [MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeBilin_apply]
  filter_upwards [hT u,
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeOp_coeFn k hX hρ hXsub
      (MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2 hX hρ hXsub η) u]
    with x hx1 hx2
  rw [hx1, hx2, lsIntegral_eq_helmholtzVolumeRaw k hX hρ hXsub η u x]

private lemma isTotalField_eq_totalField (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ)
    (η : LInfR3 X) {T : LInfR3 X →L[ℂ] LInfR3 X} (hT : IsLSOp k X η T)
    (hU : IsUnit (1 - T)) (θ : R3) {u : LInfR3 X} (hu : IsTotalField k X T θ u) :
    u = MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.totalField k hX hρ hXsub
      (MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2 hX hρ hXsub η)
      θ := by
  have hTeq := isLSOp_eq_helmholtzVolumeBilin k hX hρ hXsub η hT
  have h1 : (1 - T) u =
      MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X := by
    apply MeasureTheory.Lp.ext
    have hsub : (1 - T) u = u - T u := by rw [sub_apply, one_apply_eq_self]
    rw [hsub]
    filter_upwards [hu,
      MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave_coeFn k θ X]
      with x hx1 hx2
    exact hx1.trans hx2.symm
  have h2 : u = Ring.inverse (1 - T)
      (MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X) := by
    calc u = (Ring.inverse (1 - T) * (1 - T)) u := by rw [Ring.inverse_mul_cancel _ hU]; rfl
      _ = Ring.inverse (1 - T) ((1 - T) u) := rfl
      _ = Ring.inverse (1 - T)
            (MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X) := by
          rw [h1]
  rw [h2, hTeq]
  rfl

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
  have hTeq₁ := isLSOp_eq_helmholtzVolumeBilin k hX hρ hXsub η₁ hT₁
  have hTeq₂ := isLSOp_eq_helmholtzVolumeBilin k hX hρ hXsub η₂ hT₂
  refine MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSphereUniqueness hk hX hρ hXsub
    η₁ η₂ (hTeq₁ ▸ hU₁) (hTeq₂ ▸ hU₂) hRs fun x θ hx hθ => ?_
  have heq₁ := isTotalField_eq_totalField k hX hρ hXsub η₁ hT₁ hU₁ θ (hu₁ θ hθ)
  have heq₂ := isTotalField_eq_totalField k hX hρ hXsub η₂ hT₂ hU₂ θ (hu₂ θ hθ)
  have h := hint x θ hx hθ
  rw [heq₁, heq₂] at h
  simpa only [totalWaveAt, planeWaveFun,
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.planeWaveFun,
    MathlibExt.Analysis.Scattering.PhaselessSphere3D.sphereField,
    MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.totalWavefield3D,
    lsIntegral_eq_helmholtzVolumeRaw k hX hρ hXsub] using h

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
  have hTeq₁ := isLSOp_eq_helmholtzVolumeBilin k hX hρ hXsub η₁ hT₁
  have hTeq₂ := isLSOp_eq_helmholtzVolumeBilin k hX hρ hXsub η₂ hT₂
  refine MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessPatchUniqueness hk hX hρ hXsub
    η₁ η₂ (hTeq₁ ▸ hU₁) (hTeq₂ ▸ hU₂) hRs hUopen hUmeet fun x θ hxU hx hθ => ?_
  have heq₁ := isTotalField_eq_totalField k hX hρ hXsub η₁ hT₁ hU₁ θ (hu₁ θ hθ)
  have heq₂ := isTotalField_eq_totalField k hX hρ hXsub η₂ hT₂ hU₂ θ (hu₂ θ hθ)
  have h := hint x θ hxU hx hθ
  rw [heq₁, heq₂] at h
  simpa only [totalWaveAt, planeWaveFun,
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.planeWaveFun,
    MathlibExt.Analysis.Scattering.PhaselessSphere3D.sphereField,
    MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.totalWavefield3D,
    lsIntegral_eq_helmholtzVolumeRaw k hX hρ hXsub] using h

theorem phaseless_three_ball_separation_3d
    (k : ℝ) (s₁ s₂ s₃ : R3 → ℂ) (c₁ c₂ c₃ : R3) (r₁ r₂ r₃ t : ℝ) (hk : 0 < k)
    (hi₁ : Integrable s₁) (hi₂ : Integrable s₂) (hi₃ : Integrable s₃)
    (hL₁ : MemLp s₁ 2) (hL₂ : MemLp s₂ 2) (hL₃ : MemLp s₃ 2)
    (hs₁ : ∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0)
    (hs₂ : ∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0)
    (hs₃ : ∀ y : R3, r₃ < ‖y - c₃‖ → s₃ y = 0)
    (h12 : r₁ + r₂ < ‖c₁ - c₂‖) (h13 : r₁ + r₃ < ‖c₁ - c₃‖) (hcol : c₃ - c₁ = t • (c₂ - c₁))
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂ + s₃) ω = 0) :
    ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0 :=
  MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSeparation3 k s₁ s₂ s₃ c₁ c₂ c₃
    r₁ r₂ r₃ t hk hi₁ hi₂ hi₃ hL₁ hL₂ hL₃ hs₁ hs₂ hs₃ h12 h13 hcol hff

theorem phaseless_separation_overlap_counterexample_3d (k : ℝ) :
    ¬ ∀ (s₁ s₂ : R3 → ℂ) (c₁ c₂ : R3) (r₁ r₂ : ℝ),
      Integrable s₁ → Integrable s₂ → MemLp s₁ 2 → MemLp s₂ 2 →
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) → (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) →
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂) ω = 0) →
      ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0 :=
  MathlibExt.Analysis.Scattering.PhaselessSeparation3D.not_phaselessSeparation_of_overlap k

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
  refine ⟨?_, MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessSeparation3_hyp_nonempty hk⟩
  obtain ⟨X, hX, ρ, hρ, hXsub, η, Rs, U, hη0, hU, hRs, hUopen, hUmeet, hUne, _⟩ :=
    MathlibExt.Analysis.Scattering.PhaselessSphere3D.phaselessPatch_hyp_nonempty k
  let ηs := MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D.lInfToSupportedL2 hX hρ hXsub η
  let T := MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeBilin k hX hρ hXsub ηs
  let u := fun θ : R3 =>
    MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.totalField k hX hρ hXsub ηs θ
  refine ⟨X, hX, ρ, hρ, hXsub, η, T, u, Rs, U, hη0, ?_, hU, ?_, hRs, hUopen, hUmeet, hUne⟩
  · intro w
    show (T w : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] lsIntegral k X η w
    rw [show T = MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeOp
      k hX hρ hXsub ηs from
      MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeBilin_apply k hX hρ hXsub ηs]
    filter_upwards [MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzVolumeOp_coeFn
      k hX hρ hXsub ηs w] with x hx
    rw [hx, ← lsIntegral_eq_helmholtzVolumeRaw k hX hρ hXsub η w x]
  · intro θ _
    have hmul : (1 - T) * Ring.inverse (1 - T) = 1 := Ring.mul_inverse_cancel _ hU
    have hEq : u θ - T (u θ) =
        MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X := by
      have h1 : (1 - T) (u θ) =
          MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X := by
        change ((1 - T) * Ring.inverse (1 - T))
          (MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X) = _
        rw [hmul]; rfl
      rw [sub_apply, one_apply_eq_self] at h1
      exact h1
    rw [IsTotalField, hEq]
    exact MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave_coeFn k θ X

end PhaselessSphereScattering3DChallenge
