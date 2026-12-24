import MomentMatching.Proof.OneFlag
/-! # A test accepts with a positive chance on each coset -/
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace AllLive.Proof
open MomentMatching MomentMatching.Proof

theorem rate_pos {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ v : ι → ℝ) (ϖ ε B η : ℝ) (ψ : Rule) (E : Env ψ.ψ η) (θ' : (ι → ℤ) → ℝ → ℝ) (w : G)
    (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hg : Good Ab (fun k => ϖ / √2 * σ k) ε) (hB : 0 < B) (hp0 : 0 < pr ψ.ψ) (hD0 : D0 B ψ E ≤ 0.4)
    (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2) (hN : NearS σ v B η θ') :
    ∑' r, MomentMatching.cond (DG σ 0) (fun r => Ab r = w) r * ENNReal.ofReal (acc ψ θ' r) ≠ 0 := by
  set p := pr ψ.ψ with hpd
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hN.2 0 0)
  have hb : nsq σ v < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have hε : ε < 1 := by linarith
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hG' : (0 : ℝ) < Fintype.card G := by exact_mod_cast hG
  set A := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hAd
  set Bc := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hBd
  have hB0 : Bc ≠ 0 := by rw [hBd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hr := e1_ratio hG hε hε0
  have hψ01 : ∀ x, 0 ≤ ψ.ψ x ∧ ψ.ψ x ≤ 1 := ψ.mem
  have hpm : ∀ x, 0 ≤ E.ψp x ∧ E.ψp x ≤ 1 := fun x =>
    ⟨(hψ01 x).1.trans (E.le x x (by simpa using hη)).2, (E.bd x).2⟩
  have hmm : ∀ x, 0 ≤ E.ψm x ∧ E.ψm x ≤ 1 := fun x =>
    ⟨(E.bd x).1, (E.le x x (by simpa using hη)).1.trans (hψ01 x).2⟩
  have hacc : ∀ r : ι → ℤ, kS σ v B (fun θ => ENNReal.ofReal (E.ψm θ)) (fun k => r k) ≤ ENNReal.ofReal (acc ψ θ' r) ∧
      ENNReal.ofReal (acc ψ θ' r) ≤ kS σ v B (fun θ => ENNReal.ofReal (E.ψp θ)) (fun k => r k) := by
    intro r
    have hm : Measurable fun ξ => ψ.ψ (θ' r ξ) := ψ.meas.comp (hN.1 r)
    have hi : Integrable (fun ξ => ψ.ψ (θ' r ξ)) γ1 := integrable_bdd hm fun ξ => hψ01 _
    unfold acc kS
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ξ => (hψ01 _).1)]
    have hw : ∀ ξ, |score σ v B (fun k => (r k : ℝ)) ξ - θ' r ξ| ≤ η := fun ξ => by
      rw [abs_sub_comm]; exact hN.2 r ξ
    constructor
    · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (E.le _ _ (hw ξ)).1
    · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (E.le _ _ (hw ξ)).2
  have hsh := fun (g : ℝ → ℝ≥0∞) (hgm : Measurable g) => one_shape hA hσ hϖ hε0 hg hB hv hgm w
  have hmI := fS_int hσ hB hb (g := fun θ => ENNReal.ofReal (E.ψm θ)) (ENNReal.measurable_ofReal.comp E.mm)
  have h1I := fS_int hσ hB hb (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1I
  have hsm := hsh (fun θ => ENNReal.ofReal (E.ψm θ)) (ENNReal.measurable_ofReal.comp E.mm)
  have hs1 := hsh (fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [fS_one] at hs1 h1I
  rw [h1I, mul_one, mul_one] at hs1
  rw [hmI] at hsm
  set D := ∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) else 0
  set N := ∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) * ENNReal.ofReal (acc ψ θ' r) else 0
  have hNlo : (∑' z : ι → ℤ, if Ab z = w then fS σ v B (fun θ => ENNReal.ofReal (E.ψm θ)) (fun i => z i) else 0) ≤ N :=
    ENNReal.tsum_le_tsum fun r => by
      split_ifs
      · exact mul_le_mul' le_rfl (hacc r).1
      · exact le_rfl
  have hP := condDG_sum (σ := σ) hA hσ w (fun r => ENNReal.ofReal (acc ψ θ' r))
  set P' := ∑' r, MomentMatching.cond (DG σ 0) (fun r => Ab r = w) r * ENNReal.ofReal (acc ψ θ' r) with hP'd
  have hlo : ENNReal.ofReal (1 / e1r ε) * ENNReal.ofReal (∫ u, E.ψm u ∂γ1) ≤ P' := by
    rw [hP, ← hr.2]
    exact ratio_ge (x := N) (y := D) (a := A) (b := Bc) (I := 1) hB0 ENNReal.ofReal_ne_top one_ne_zero ENNReal.one_ne_top (by
        rw [one_mul, ofReal_integral_eq_lintegral_ofReal (integrable_bdd E.mm hmm)
          (Filter.Eventually.of_forall fun x => (hmm x).1)]
        exact hsm.1.trans hNlo) (by rw [mul_one]; exact hs1.2)
  have he1 : 0 < e1r ε := div_pos (by linarith) (by linarith)
  have hIpp : p ≤ ∫ u, E.ψp u ∂γ1 := integral_mono (integrable_bdd ψ.meas hψ01) (integrable_bdd E.mp hpm)
    fun x => (E.le x x (by simpa using hη)).2
  have hD := D0_eq B ψ E hη hp0
  have hDv : D0 B ψ E * p = (∫ u, E.ψp u ∂γ1) - ∫ u, E.ψm u ∂γ1 := by
    rw [hD]; exact div_mul_cancel₀ _ hp0.ne'
  have pos : 0 < ∫ u, E.ψm u ∂γ1 := by nlinarith
  exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.ofReal_pos.2 pos).ne') hlo).ne'
end AllLive.Proof
