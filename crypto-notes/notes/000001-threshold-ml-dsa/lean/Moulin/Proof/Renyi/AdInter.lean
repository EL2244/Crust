import Shared.Gauss.Lemmas.RenyiCore
import Moulin.Proof.Renyi.AdInterSup
import Moulin.Proof.Renyi.OneLem
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]

lemma qpow {q d : ℝ} (hq : 0 < q) {a : ℕ} (ha : 1 ≤ a) : q * (d / q) ^ a = d ^ a / q ^ (a - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [div_pow, Nat.add_sub_cancel]
  field_simp
  ring

theorem core (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) {a : ℕ} (ha : 2 ≤ a) (μ : Measure A₀) [IsProbabilityMeasure μ]
    {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ)
    {E : Set (Hs A₀ ι T)} (hE : MeasurableSet E) (R1 Ψ1 : St ι J V → ℝ)
    (hR1m : ∀ d, Measurable fun y => R1 (d, y)) (hΨ1m : ∀ d, Measurable fun y => Ψ1 (d, y))
    (hR10 : ∀ s, 0 ≤ R1 s) (hR1le : ∀ s, R1 s ≤ Rp S ρ A s) (_hΨ0 : ∀ s, 0 ≤ Ψ1 s)
    (hRΨ : ∀ (h : Hs A₀ ι T) B, R1 (stB Y ch B T h) ^ a / Rp S ρ A.sim (stB Y ch B T h) ^ (a - 1) ≤
      Ψ1 (stB Y ch B T h))
    {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hΨint : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤
      ENNReal.ofReal K1)
    {K2 : ℝ≥0∞}
    (hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
      ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤ K2) :
    proc S ρ A μ ch hch T E ≤
      ENNReal.ofReal K1 ^ (1 / (a : ℝ)) * proc S ρ A.sim μ ch hch T E ^ (((a : ℝ) - 1) / a) + K2 := by
  have hgs0 : ∀ j b, 0 ≤ A.g j b := fun j b => (hg0 j b).le
  have hgs1 : ∀ j b, A.g j b ≤ 1 := fun j b => (hg1 j b).le
  have := K0_finite hgs0 hgs1 ch hch
  have := Renyi.finite_law μ (K0 A ch hch) T
  set Base := Renyi.law μ (K0 A ch hch) T
  have hms : ∀ (f : St ι J V → ℝ), (∀ d, Measurable fun y => f (d, y)) →
      Measurable fun h : Hs A₀ ι T => ∏ B, f (stB Y ch B T h) := fun f hf =>
    Finset.measurable_prod _ fun B _ => meas_state Y ch hch B T hf
  have hRpm := Rp_meas hL S hρ hg0 hg1 (A := A)
  have hQm := Rp_meas hL S hρ hg0 hg1 (A := A.sim)
  set Dp : Hs A₀ ι T → ℝ := fun h => ∏ B, Rp S ρ A (stB Y ch B T h)
  set D1 : Hs A₀ ι T → ℝ := fun h => ∏ B, R1 (stB Y ch B T h)
  set Dq : Hs A₀ ι T → ℝ := fun h => ∏ B, Rp S ρ A.sim (stB Y ch B T h)
  set DΨ : Hs A₀ ι T → ℝ := fun h => ∏ B, Ψ1 (stB Y ch B T h)
  have hDpm : Measurable Dp := hms _ hRpm
  have hD1m : Measurable D1 := hms _ hR1m
  have hDqm : Measurable Dq := hms _ hQm
  have hDΨm : Measurable DΨ := hms _ hΨ1m
  have hQpos : ∀ s, 0 < Rp S ρ A.sim s := Rp_sim_pos hL S hρ hg0 hg1
  have hDq0 : ∀ h, 0 < Dq h := fun h => prod_pos fun B _ => hQpos _
  have hD10 : ∀ h, 0 ≤ D1 h := fun h => prod_nonneg fun B _ => hR10 _
  have hRp0 : ∀ s, 0 ≤ Rp S ρ A s := Rp_nonneg hρ hg0 hg1 hp0 hp1
  have hsim0 : ∀ j b x, 0 ≤ A.sim.p j b x := fun j b x => hgs0 j b
  have hsim1 : ∀ j b x, A.sim.p j b x ≤ 1 := fun j b x => hgs1 j b
  have vR := proc_apply hL S hρ hg0 hg1 hp0 hp1 μ hch hLeg T hE
  have vS := proc_apply hL S hρ (A := A.sim) hg0 hg1 hsim0 hsim1 μ hch hLeg T hE
  have eK : K0 A.sim ch hch = K0 A ch hch := rfl
  rw [eK] at vS
  set ν := Base.withDensity fun h => ENNReal.ofReal (D1 h)
  have step1 : proc S ρ A μ ch hch T E ≤ ν E + K2 := by
    rw [vR, withDensity_apply _ hE, withDensity_apply _ hE]
    have pw : ∀ h, ENNReal.ofReal (Dp h) ≤ ENNReal.ofReal (D1 h) +
        ∑ B, ENNReal.ofReal ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) := fun h => by
      have hterm : ∀ B ∈ (univ : Finset β), 0 ≤ (Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h) := fun B _ =>
        mul_nonneg (sub_nonneg.2 (hR1le _)) (prod_nonneg fun _ _ => hRp0 _)
      rw [← ENNReal.ofReal_sum_of_nonneg hterm, ← ENNReal.ofReal_add (hD10 h)
        (sum_nonneg hterm)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := prod_sub_le univ (fun B => Rp S ρ A (stB Y ch B T h)) (fun B => R1 (stB Y ch B T h))
        (fun B => hR10 _) (fun B => hR1le _)
      simp only [Dp, D1]
      linarith
    have hsm : Measurable fun h : Hs A₀ ι T => ∑ B, ENNReal.ofReal
        ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
          ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) :=
      Finset.measurable_sum _ fun B _ => (((meas_state Y ch hch B T hRpm).sub
        (meas_state Y ch hch B T hR1m)).mul (Finset.measurable_prod _ fun B' _ =>
          meas_state Y ch hch B' T hRpm)).ennreal_ofReal
    calc ∫⁻ h in E, ENNReal.ofReal (Dp h) ∂Base
        ≤ ∫⁻ h in E, (ENNReal.ofReal (D1 h) + ∑ B, ENNReal.ofReal
          ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h))) ∂Base := lintegral_mono fun h => pw h
      _ = ∫⁻ h in E, ENNReal.ofReal (D1 h) ∂Base + ∫⁻ h in E, ∑ B, ENNReal.ofReal
          ((Rp S ρ A (stB Y ch B T h) - R1 (stB Y ch B T h)) *
            ∏ B' ∈ univ.erase B, Rp S ρ A (stB Y ch B' T h)) ∂Base :=
          lintegral_add_left hD1m.ennreal_ofReal _
      _ ≤ ∫⁻ h in E, ENNReal.ofReal (D1 h) ∂Base + K2 := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hdiff
  have hΦ : ∀ h, Dq h * (D1 h / Dq h) ^ a ≤ DΨ h := fun h => by
    have e : Dq h * (D1 h / Dq h) ^ a = ∏ B, (R1 (stB Y ch B T h) ^ a /
        Rp S ρ A.sim (stB Y ch B T h) ^ (a - 1)) := by
      rw [qpow (hDq0 h) (by omega), Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow]
    rw [e]
    exact prod_le_prod₀ (fun B _ => div_nonneg (pow_nonneg (hR10 _) _) (pow_nonneg (hQpos _).le _))
      fun B _ => hRΨ h B
  have hΦ0 : ∀ h, 0 ≤ Dq h * (D1 h / Dq h) ^ a := fun h =>
    mul_nonneg (hDq0 h).le (pow_nonneg (div_nonneg (hD10 h) (hDq0 h).le) _)
  have hΦm : Measurable fun h => Dq h * (D1 h / Dq h) ^ a := hDqm.mul ((hD1m.div hDqm).pow_const _)
  have hlΦ : ∫⁻ h, ENNReal.ofReal (Dq h * (D1 h / Dq h) ^ a) ∂Base ≤ ENNReal.ofReal K1 :=
    (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hΦ h)).trans hΨint
  have hiΦ : Integrable (fun h => Dq h * (D1 h / Dq h) ^ a) Base :=
    ⟨hΦm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hΦ0)]
      exact hlΦ.trans_lt ENNReal.ofReal_lt_top⟩
  have hiQ : Integrable Dq Base := by
    refine ⟨hDqm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => (hDq0 h).le)]
    have hs := Rp_sup hL S hρ (A := A.sim) hg0 hg1
    have := supProd hgs0 hgs1 μ hch (fun _ => Rp S ρ A.sim) le_rfl (fun _ s => (hQpos s).le)
      (fun _ => hQm) (fun t h B j b hc => ⟨hs.int _ j b (free_of_legal hLeg hc),
        hs.le _ j b (free_of_legal hLeg hc)⟩) T
    refine this.trans_lt ?_
    simp [Rp_init hL S hρ (A := A.sim) hg0 hg1]
  have hS := S_cut Base hD1m hDqm hD10 (fun h => le_rfl) hDq0 hiQ MeasurableSet.univ a
    (by omega) hiΦ.integrableOn
  simp only [Set.indicator_univ, Measure.restrict_univ] at hS
  have hint : ∫ h, Dq h * (D1 h / Dq h) ^ a ∂Base ≤ K1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hΦ0)
      hΦm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK1 hlΦ
  have hS' : Renyi.S a ν (Base.withDensity fun h => ENNReal.ofReal (Dq h)) ≤ ENNReal.ofReal K1 :=
    hS.trans (ENNReal.ofReal_le_ofReal hint)
  have ha' : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hdom := Renyi.dom_of_S_le ha' ENNReal.ofReal_ne_top hS'
  have hev := hdom.event ha' hE
  rw [vS]
  exact step1.trans (add_le_add hev le_rfl)

end Moulin.Proof.Renyi.Ad.Inter
