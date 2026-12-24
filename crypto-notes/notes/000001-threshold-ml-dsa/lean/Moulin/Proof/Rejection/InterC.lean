import Moulin.Proof.Rejection.InterA
import Moulin.Proof.Renyi.AdInter
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Moulin.Proof.Outcomes.Blocks
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes Moulin.Proof.Outcomes.InterD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]
variable {ρ : ℝ} {Smax cap : β → ℝ} {A : β → ActsD Y V D}
theorem coreB (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hp0 : ∀ B j a d x, 0 ≤ (A B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A B).p j a d x ≤ 1) (hshut : ∀ B j a d x, (A B).g j a d = 0 → (A B).p j a d x = 0)
    (hbe : ∀ B j b x, 0 ≤ (A B).beL ρ (Smax B) (cap B) j b x) {a : ℕ} (ha : 2 ≤ a) (S : Src Ξ ι)
    (μ : Measure A₀) [IsProbabilityMeasure μ] {ch : ∀ t, HsD A₀ D ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : LegalD ch) (T : ℕ) {E : Set (HsD A₀ D ι T)}
    (hE : MeasurableSet E) (R1 Ψ1 : β → St ι J (V × D) → ℝ)
    (hR1m : ∀ B dd, Measurable fun y => R1 B (dd, y)) (hΨ1m : ∀ B dd, Measurable fun y => Ψ1 B (dd, y))
    (hR10 : ∀ B s, 0 ≤ R1 B s) (hR1le : ∀ B s, R1 B s ≤ RpL S ρ (Smax B) (cap B) (A B) s)
    (hRΨ : ∀ (h : HsL A₀ D ι T) B, R1 B (stL Y ch B T h) ^ a /
      Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim (stL Y ch B T h) ^ (a - 1) ≤ Ψ1 B (stL Y ch B T h))
    {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hΨint : ∫⁻ h, ENNReal.ofReal (∏ B, Ψ1 B (stL Y ch B T h))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤ ENNReal.ofReal K1)
    {K2 : ℝ≥0∞}
    (hdiff : ∫⁻ h, ∑ B, ENNReal.ofReal ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
      ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h))
        ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤ K2) :
    procB S ρ A μ ch hch T E ≤
      ENNReal.ofReal K1 ^ (1 / (a : ℝ)) * procB S ρ (fun B => (A B).sim) μ ch hch T E ^ (((a : ℝ) - 1) / a) + K2 := by
  have hKf : ∀ t, IsFiniteKernel (K0B A ρ Smax cap ch hch t) := fun t =>
    K0B_finite h0 hpos hlt ch hch t
  have := Mldsa.Renyi.finite_law μ (K0B A ρ Smax cap ch hch) T
  set Base := Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T
  have hg0' : ∀ B j b, 0 < ((A B).lab ρ (Smax B) (cap B)).g j b := fun B j b => hpos B j b.1
  have hg1' : ∀ B j b, ((A B).lab ρ (Smax B) (cap B)).g j b < 1 := fun B j b => hlt B j b.1
  have hL : SpecLik ι J (V × D) := specLik
  have hms : ∀ (f : β → St ι J (V × D) → ℝ), (∀ B d, Measurable fun y => f B (d, y)) →
      Measurable fun h : HsL A₀ D ι T => ∏ B, f B (stL Y ch B T h) := fun f hf =>
    Finset.measurable_prod _ fun B _ => meas_stateL Y ch hch B T (hf B)
  have hRpm := fun B => RpL_meas (Smax := Smax B) (cap := cap B) (A := A B) hρ (hpos B) (hlt B) S
  have hQm := fun B => Rp_meas hL S hρ (A := ((A B).lab ρ (Smax B) (cap B)).sim) (hg0' B) (hg1' B)
  set Dp : HsL A₀ D ι T → ℝ := fun h => ∏ B, RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h)
  set D1 : HsL A₀ D ι T → ℝ := fun h => ∏ B, R1 B (stL Y ch B T h)
  set Dq : HsL A₀ D ι T → ℝ := fun h => ∏ B, Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim (stL Y ch B T h)
  set DΨ : HsL A₀ D ι T → ℝ := fun h => ∏ B, Ψ1 B (stL Y ch B T h)
  have hD1m : Measurable D1 := hms _ hR1m
  have hDqm : Measurable Dq := hms (fun B => Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim) hQm
  have hQpos : ∀ B s, 0 < Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim s := fun B => Rp_sim_pos hL S hρ (hg0' B) (hg1' B)
  have hDq0 : ∀ h, 0 < Dq h := fun h => prod_pos fun B _ => hQpos _ _
  have hD10 : ∀ h, 0 ≤ D1 h := fun h => prod_nonneg fun B _ => hR10 _ _
  have hRp0 : ∀ B s, 0 ≤ RpL S ρ (Smax B) (cap B) (A B) s := fun B => RpL_nonneg hρ (h0 B) (hpos B) (hlt B) (hp0 B) (hbe B) S
  have vR := procB_apply (Smax := Smax) (cap := cap) hρ h0 hpos hlt (fun B => wts_real (h0 B) (hpos B) (hp0 B) (hshut B) (hbe B))
    hp0 hp1 S μ hch hLeg T hE
  have vS := procB_apply (Smax := Smax) (cap := cap) (A' := fun B => (A B).sim) hρ h0 hpos hlt
    (fun B => wts_sim (ρ := ρ) (Smax := Smax B) (cap := cap B) (h0 B) (hpos B) (hlt B)) (fun B j a d _ => h0 B j a d) (fun B j a _ => (hlt B j a).le) S μ hch hLeg T hE
  have hE' : MeasurableSet (projH T ⁻¹' E) := measurable_projH T hE
  set ν := Base.withDensity fun h => ENNReal.ofReal (D1 h)
  have step1 : procB S ρ A μ ch hch T E ≤ ν (projH T ⁻¹' E) + K2 := by
    rw [vR, withDensity_apply _ hE', withDensity_apply _ hE']
    have pw : ∀ h, ENNReal.ofReal (Dp h) ≤ ENNReal.ofReal (D1 h) +
        ∑ B, ENNReal.ofReal ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
          ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h)) := fun h => by
      have hterm : ∀ B ∈ (univ : Finset β), 0 ≤ (RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) -
          R1 B (stL Y ch B T h)) * ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h) :=
        fun B _ => mul_nonneg (sub_nonneg.2 (hR1le _ _)) (prod_nonneg fun _ _ => hRp0 _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg hterm, ← ENNReal.ofReal_add (hD10 h) (sum_nonneg hterm)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := prod_sub_le univ (fun B => RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h))
        (fun B => R1 B (stL Y ch B T h)) (fun B => hR10 _ _) (fun B => hR1le _ _)
      simp only [Dp, D1]
      linarith
    have hsm : Measurable fun h : HsL A₀ D ι T => ∑ B, ENNReal.ofReal
        ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
          ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h)) :=
      Finset.measurable_sum _ fun B _ => (((meas_stateL Y ch hch B T (hRpm B)).sub
        (meas_stateL Y ch hch B T (hR1m B))).mul (Finset.measurable_prod _ fun B' _ =>
          meas_stateL Y ch hch B' T (hRpm B'))).ennreal_ofReal
    calc ∫⁻ h in projH T ⁻¹' E, ENNReal.ofReal (Dp h) ∂Base
        ≤ ∫⁻ h in projH T ⁻¹' E, (ENNReal.ofReal (D1 h) + ∑ B, ENNReal.ofReal
          ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
            ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h))) ∂Base :=
          lintegral_mono fun h => pw h
      _ = ∫⁻ h in projH T ⁻¹' E, ENNReal.ofReal (D1 h) ∂Base + ∫⁻ h in projH T ⁻¹' E, ∑ B, ENNReal.ofReal
          ((RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h) - R1 B (stL Y ch B T h)) *
            ∏ B' ∈ univ.erase B, RpL S ρ (Smax B') (cap B') (A B') (stL Y ch B' T h)) ∂Base :=
          lintegral_add_left hD1m.ennreal_ofReal _
      _ ≤ ∫⁻ h in projH T ⁻¹' E, ENNReal.ofReal (D1 h) ∂Base + K2 := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hdiff
  have hΦ : ∀ h, Dq h * (D1 h / Dq h) ^ a ≤ DΨ h := fun h => by
    have e : Dq h * (D1 h / Dq h) ^ a = ∏ B, (R1 B (stL Y ch B T h) ^ a /
        Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim (stL Y ch B T h) ^ (a - 1)) := by
      rw [qpow (hDq0 h) (by omega), Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow]
    rw [e]
    exact prod_le_prod₀ (fun B _ => div_nonneg (pow_nonneg (hR10 _ _) _) (pow_nonneg (hQpos _ _).le _))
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
    have hs := fun B => Rp_sup hL S hρ (A := ((A B).lab ρ (Smax B) (cap B)).sim) (hg0' B) (hg1' B)
    have := supProdB (ρ := ρ) (Smax := Smax) (cap := cap) h0 hpos hlt μ hch
      (fun B => Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim) le_rfl (fun B s => (hQpos B s).le) hQm
      (fun t h B j a hc => by
        have hfree := free_of_legalL (Y := Y) hLeg hc
        refine ⟨fun d => (hs B).int _ j (a, d) hfree, ?_⟩
        calc (A B).EstepD ρ (Smax B) (cap B) (Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim) (stL Y ch B t h) j a
            ≤ ∑ d, (A B).w j a d * (1 * Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim (stL Y ch B t h)) :=
              sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ((hs B).le _ j (a, d) hfree)
                (w_nonneg (h0 B) j a d)
          _ = 1 * Rp S ρ ((A B).lab ρ (Smax B) (cap B)).sim (stL Y ch B t h) := by
              rw [← sum_mul, sum_w (hpos B), one_mul]) T
    refine this.trans_lt ?_
    simp [fun B => Rp_init hL S hρ (A := ((A B).lab ρ (Smax B) (cap B)).sim) (hg0' B) (hg1' B)]
  have hS := S_cut Base hD1m hDqm hD10 (fun h => le_rfl) hDq0 hiQ MeasurableSet.univ a
    (by omega) hiΦ.integrableOn
  simp only [Set.indicator_univ, Measure.restrict_univ] at hS
  have hint : ∫ h, Dq h * (D1 h / Dq h) ^ a ∂Base ≤ K1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hΦ0)
      hΦm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK1 hlΦ
  have hS' : Mldsa.Renyi.S a ν (Base.withDensity fun h => ENNReal.ofReal (Dq h)) ≤ ENNReal.ofReal K1 :=
    hS.trans (ENNReal.ofReal_le_ofReal hint)
  have ha' : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hdom := Mldsa.Renyi.dom_of_S_le ha' ENNReal.ofReal_ne_top hS'
  have hev := hdom.event ha' hE'
  rw [vS]
  exact step1.trans (add_le_add hev le_rfl)

end Moulin.Proof.Outcomes.Blocks
