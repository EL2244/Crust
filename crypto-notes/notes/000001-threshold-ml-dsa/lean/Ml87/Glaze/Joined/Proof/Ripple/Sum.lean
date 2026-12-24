import Ml87.Glaze.Joined.Proof.Ripple.Sums
import Ml87.Glaze.Joined.Proof.Ripple.Comb64
import Ml87.Glaze.Joined.Proof.Ripple.Gauss
-- A copy of `Glaze.Joined.Proof.Ripple.Sum` at the constants of ML-DSA-87.
/-! # The comb after scores with any distributions -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix


section Table
open Complex
variable {N : ℕ} (table : Fin N → ℝ) {D : ℝ}
theorem combDensity_nonneg (D x : ℝ) : 0 ≤ combDensity N table D x :=
  tsum_nonneg fun _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
/-- The comb times `e^x`, in the mean over a shift with the distribution `μ`. -/
theorem comb_mean (hN : 0 < N) (hD : D ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : ∃ e : ℝ, -1 ≤ e ∧
    |e| ≤ 2 * ∑' k : ℕ, ‖coeff table (k + 1)‖ * Real.exp (-freq (k + 1) ^ 2 * D ^ 2 / 2) * ‖charFun μ (freq (k + 1))‖ ∧
    ∫⁻ s, .ofReal (combDensity N table D (x - s) * Real.exp (x - s)) ∂μ = .ofReal (level table * (1 + e)) := by
  have hS0 := tableSum_zero_pos table hN
  have hL := log_two_pos'
  have hC : 0 < level table := by unfold level; positivity
  set S0 := ∑ J, Real.exp (table J) with hS0def
  set g : ℤ → ℝ := fun n => Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) with hgdef
  have hg : Summable g := summable_dither_weights hD
  have hS0' : (S0 : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
  set T : ℤ → ℝ → ℂ := fun n s => (g n : ℂ) * cexp (-I * (freq n : ℂ) * ((x - s - D ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n / (S0 : ℂ) with hT
  have hTn (n s) : ‖T n s‖ = g n * ‖tableSum table n‖ / S0 := by
    simp only [T, norm_div, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_of_nonneg hS0.le, g]
  have hTle (n s) : ‖T n s‖ ≤ g n := by
    rw [hTn, div_le_iff₀ hS0]
    exact mul_le_mul_of_nonneg_left (norm_tableSum_le table n) (Real.exp_pos _).le
  have hTc (n) : Continuous (T n) := by simp only [T]; fun_prop
  have hTi (n) : Integrable (T n) μ := .of_bound (hTc n).aestronglyMeasurable (g n) (.of_forall (hTle n))
  set ψ : ℝ → ℝ := fun s => combDensity N table D (x - s) * Real.exp (x - s) / level table with hψ
  have ψ0 (s) : 0 ≤ ψ s := div_nonneg (mul_nonneg (combDensity_nonneg ..) (Real.exp_pos _).le) hC.le
  have main (s) : (ψ s : ℂ) = ∑' n, T n s := by
    have e : (∑' n : ℤ, (Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) : ℂ) * cexp (-I * (freq n : ℂ) * ((x - s - D ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n) =
        (S0 : ℂ) * ∑' n, T n s := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [T, g]
      field_simp
    rw [hψ, ofReal_div, comb_fourier table D hN hD (x - s), e]
    unfold level
    rw [← hS0def]
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hL' : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  have ψc : Continuous ψ := by
    have : ψ = fun s => (∑' n, T n s).re := funext fun s => by rw [← main, ofReal_re]
    rw [this]
    exact continuous_re.comp (continuous_tsum hTc hg hTle)
  have ψi : Integrable ψ μ := .of_bound ψc.aestronglyMeasurable (∑' n, g n) (.of_forall fun s => by
    rw [← Complex.norm_real, main]; exact tsum_of_norm_bounded hg.hasSum fun n => hTle n s)
  set F : ℤ → ℂ := fun n => ∫ s, T n s ∂μ with hF
  have hFe (n) : F n = (g n : ℂ) * cexp (-I * (freq n : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n / (S0 : ℂ) * charFun μ (freq n) := by
    rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have : cexp (-I * (freq n : ℂ) * ((x - s - D ^ 2 / 2 : ℝ) : ℂ)) = cexp (-I * (freq n : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) * cexp (freq n * s * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [T, this]; ring
  have hFn (n) : ‖F n‖ = g n * ‖tableSum table n‖ / S0 * ‖charFun μ (freq n)‖ := by
    simp only [hFe, norm_div, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_of_nonneg hS0.le, g]
  have hFle (n) : ‖F n‖ ≤ g n := by
    rw [hFn, ← hTn n 0]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans (hTle n 0)
  have hFs : Summable F := Summable.of_norm_bounded hg hFle
  have hF0 : F 0 = 1 := by
    simp only [hFe, g, freq_zero, tableSum_zero, ← hS0def]
    simp [hS0']
  have int : ((∫ s, ψ s ∂μ : ℝ) : ℂ) = ∑' n, F n := by
    rw [← integral_complex_ofReal, integral_tsum_of_summable_integral_norm hTi (by
      simp only [hTn, integral_const, probReal_univ, one_smul]
      exact hg.of_nonneg_of_le (fun n => hTn n 0 ▸ norm_nonneg _) fun n => hTn n 0 ▸ hTle n 0)]
    exact integral_congr_ae (.of_forall main)
  refine ⟨∫ s, ψ s ∂μ - 1, by linarith [integral_nonneg (μ := μ) (f := ψ) ψ0], ?_, ?_⟩
  · set G : ℤ → ℂ := fun n => if n = 0 then 0 else F n with hGdef
    have hsplit : ∑' n, F n - 1 = ∑' n, G n := by rw [hFs.tsum_eq_add_tsum_ite 0, hF0]; ring
    set H : ℤ → ℝ := fun n => if n = 0 then 0 else g n * ‖tableSum table n‖ / S0 * ‖charFun μ (freq n)‖ with hHdef
    have hGH (n) : ‖G n‖ = H n := by by_cases h : n = 0 <;> simp [G, H, h, hFn]
    have hH : Summable H := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
      · rw [← hGH]; exact norm_nonneg _
      · rw [← hGH]; by_cases h : n = 0
        · simp [G, h]; exact (Real.exp_pos _).le
        · simp only [G, h, if_false]; exact hFle n
    have hbound : |∫ s, ψ s ∂μ - 1| ≤ ∑' n, H n := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub, int, ofReal_one, hsplit]
      exact (norm_tsum_le_tsum_norm (hH.congr fun n => (hGH n).symm)).trans_eq (tsum_congr hGH)
    have hpair (n : ℕ) : H n + H (-n) = if n = 0 then 0 else 2 * (‖coeff table n‖ * g n * ‖charFun μ (freq n)‖) := by
      by_cases h : n = 0
      · subst h; simp [H]
      · have h1 : (n : ℤ) ≠ 0 := by exact_mod_cast h
        have h2 : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr h1
        have hgneg : g (-n) = g n := by simp only [g, freq_neg, neg_sq]
        simp only [H, h1, h2, if_false, h, hgneg, coeff_eq, norm_div, norm_tableSum_neg, tableSum_zero, freq_neg, charFun_neg, Complex.norm_conj,
          ← hS0def, Complex.norm_of_nonneg hS0.le]
        ring
    have hsumH := hH.hasSum.nat_add_neg
    have hH0 : H 0 = 0 := by simp [H]
    rw [hH0, add_zero] at hsumH
    refine hbound.trans (le_of_eq ?_)
    rw [← hsumH.tsum_eq]
    simp_rw [hpair]
    have hs2 : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else 2 * (‖coeff table n‖ * g n * ‖charFun μ (freq n)‖) := hsumH.summable.congr hpair
    rw [hs2.tsum_eq_zero_add]
    simp only [if_true, zero_add, Nat.succ_ne_zero, if_false, g]
    rw [tsum_mul_left]
    push_cast
    rfl
  · rw [add_sub_cancel, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (ψi.const_mul _) (.of_forall fun s => mul_nonneg hC.le (ψ0 s))]
    exact lintegral_congr fun s => by rw [hψ, mul_div_cancel₀ _ hC.ne']
end Table

/-- The comb of a line after a normal value, for a table of `N` points. -/
theorem terms_onGrid {L : Line} {N : ℕ} [NeZero N] {pts : Fin N → ℕ} (hp : L.tooth = (Common.unif (Fin N)).map pts) (a : ℝ) {V : ℝ} (hV : 0 < V) (v : ℤ) :
    terms L Set.univ (onGrid (a - V / 2) V) v = .ofReal (unit * combDensity N (fun J => pts J * unit) √V (v * unit - a)) := by
  have hu := Grid.unit_mem.1
  have hD0 : √V ≠ 0 := (sqrt_pos.2 hV).ne'
  have hsq : √V ^ 2 = V := Real.sq_sqrt hV.le
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hnn (K : ℤ) (J : Fin N) : 0 ≤ (2 : ℝ) ^ (-(K + 1)) / N * gaussianPDFReal (-√V ^ 2 / 2) (√V ^ 2).toNNReal (v * unit - a - (K * log 2 + pts J * unit)) :=
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
  rw [ENNReal.ofReal_mul hu.le, combDensity, ENNReal.ofReal_tsum_of_nonneg (fun K => sum_nonneg fun J _ => hnn K J) (summable_comb_terms _ _ hD0 _),
    ← ENNReal.tsum_mul_left, terms, tsum_univ fun K : ℤ => 2 ^ (-(K + 1)) * mean L.tooth fun e => onGrid (a - V / 2) V (v - K * (3 * 2 ^ 37) - e)]
  refine tsum_congr fun K => ?_
  rw [hp, mean_map, mean_unif, Fintype.card_fin, ENNReal.ofReal_sum_of_nonneg fun J _ => hnn K J, div_eq_mul_inv, sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have e2 : ((v - K * (3 * 2 ^ 37) - pts J : ℤ) : ℝ) * unit - a = v * unit - a - (K * log 2 + pts J * unit) := by
    have : log 2 = 3 * 2 ^ 37 * unit := by unfold unit; field_simp
    rw [this]; push_cast; ring
  rw [onGrid, hsq, show a - V / 2 = -V / 2 + a by ring, gaussianPDFReal_shift, e2, ENNReal.ofReal_mul hu.le,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos N0, ← Real.rpow_intCast,
    ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.rpow_intCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv (_ ^ _)]
  ring
/-- Each line has such a table. -/
theorem exists_table (L : Line) : ∃ (N : ℕ) (_ : NeZero N) (pts : Fin N → ℕ), L.tooth = (Common.unif (Fin N)).map pts ∧
    (∀ k : ℕ, coef L k = ‖coeff (fun J => pts J * unit) k‖) ∧ lev L = level fun J => pts J * unit := by
  by_cases h : L.comb = 64
  · exact ⟨64, inferInstance, fun J => shortComb.getD J 0, (by rw [Line.tooth, if_pos h]; exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure']), fun _ => if_pos h, if_pos h⟩
  · exact ⟨128, inferInstance, fun J => combIntegers.getD J 0, (by rw [Line.tooth, if_neg h]; exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure']), fun _ => if_neg h, if_neg h⟩
variable {ι : Type} [Fintype ι]
theorem measurable_sumMass (n : ℤ) : Measurable fun θ : ι → ℝ => sumMass (fun i => dithered (θ i)) n :=
  Measurable.ennreal_tsum fun m => by
    split_ifs
    exacts [Finset.measurable_prod _ fun i _ => (measurable_dithered _).comp (measurable_pi_apply i), measurable_const]
/-- Independent scores as one integral. -/
theorem sumMass_untilted (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (n : ℤ) : sumMass (fun i => untilted (ν i)) n =
    ∫⁻ θ, .ofReal (exp (-∑ i, θ i)) * sumMass (fun i => dithered (θ i)) n ∂Measure.pi ν := by
  have m (k : ℤ) : Measurable fun θ : ℝ => ENNReal.ofReal (exp (-θ)) * dithered θ k := Measurable.mul (by fun_prop) (measurable_dithered k)
  have e (k : ι → ℤ) (θ : ι → ℝ) : ENNReal.ofReal (exp (-∑ i, θ i)) * ∏ i, dithered (θ i) (k i) = ∏ i, .ofReal (exp (-θ i)) * dithered (θ i) (k i) := by
    rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, sum_neg_distrib]
  simp only [sumMass, ← ENNReal.tsum_mul_left, mul_ite, mul_zero, e]
  rw [lintegral_tsum fun k => by
    split_ifs
    exacts [(Finset.measurable_prod _ fun i _ => (m _).comp (measurable_pi_apply i)).aemeasurable, aemeasurable_const]]
  refine tsum_congr fun k => ?_
  split_ifs
  exacts [(lintegral_pi_prod ν fun i => m (k i)).symm, lintegral_zero.symm]

/-- **The comb after scores.** The sum with `E_∞` is exponential up to a ripple, whose coefficients fall with the characteristic functions of the scores. -/
theorem comb_laws (L : Line) {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (v : ℤ) :
    ∃ e : ℝ, -1 ≤ e ∧ |e| ≤ 2 * ∑' k : ℕ, coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i) (freq (k + 1))‖ ∧
      Within ((1 + 2⁻¹ ^ 200) ^ (2 * Fintype.card ι)) (terms L Set.univ (sumMass fun i => untilted (ν i)) v)
        (.ofReal (unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e))) := by
  obtain ⟨N, _, pts, hp, hc, hl⟩ := exists_table L
  have hu := Grid.unit_mem.1
  have hs := Grid.r2_pos.trans_le Grid.r2_le
  have c1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set V : ℝ := Fintype.card ι * s2 with hV
  have V1 : r2 ≤ V := Grid.r2_le.trans (le_mul_of_one_le_left hs.le c1)
  have V0 : 0 < V := Grid.r2_pos.trans_le V1
  have ms : Measurable fun θ : ι → ℝ => ∑ i, θ i := by fun_prop
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi ν) ms.aemeasurable).2 inferInstance
  set x : ℝ := v * unit - Fintype.card ι * unit ^ 2 / 24 with hx
  obtain ⟨e, e1, e2, e3⟩ := comb_mean (fun J => pts J * unit) (NeZero.pos N) (sqrt_pos.2 V0).ne' ((Measure.pi ν).map fun θ => ∑ i, θ i) x
  refine ⟨e, e1, e2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two), ?_⟩
  · have top : Summable fun k : ℕ => coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i) (freq (k + 1))‖ :=
      dither_sum.1.of_nonneg_of_le (fun k => by have := (coef_mem L (k + 1)).1; positivity) fun k =>
        (mul_le_of_le_one_right (by have := (coef_mem L (k + 1)).1; positivity) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_charFun_le_one _)).trans
          (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2)
    have le (k : ℕ) : ‖coeff (fun J => pts J * unit) (k + 1)‖ * exp (-freq (k + 1) ^ 2 * √V ^ 2 / 2) * ‖charFun ((Measure.pi ν).map fun θ => ∑ i, θ i) (freq (k + 1))‖ ≤
        coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i) (freq (k + 1))‖ := by
      rw [hc, charFun_map_sum_pi_eq_prod, Finset.prod_apply, norm_prod, sq_sqrt V0.le, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)) (prod_nonneg fun _ _ => norm_nonneg _)
      nlinarith [sq_nonneg (freq (k + 1))]
    exact (top.of_nonneg_of_le (fun k => by positivity) le).tsum_le_tsum le top
  · have near (θ : ι → ℝ) (n : ℤ) : Within ((1 + 2⁻¹ ^ 200) ^ (2 * Fintype.card ι)) (sumMass (fun i => dithered (θ i)) n)
        (onGrid (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24 - V / 2) V n) := by
      have := (Within.sumMass (fun i n => dithered_within (θ i) n) n).trans (sumMass_onGrid (fun i => θ i - r2 / 2) (fun _ => s2) (fun _ => Grid.r2_le) n)
      rw [← pow_add, ← two_mul] at this
      convert this using 2
      · simp only [hV, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, s2, r2]; ring
      · simp only [hV, sum_const, card_univ, nsmul_eq_mul]
    have mw : Measurable fun θ : ι → ℝ => ENNReal.ofReal (exp (-∑ i, θ i)) := by fun_prop
    have md : Measurable fun s : ℝ => ENNReal.ofReal (combDensity N (fun J => pts J * unit) √V (x - s) * exp (x - s)) := by
      have (s : ℝ) : ENNReal.ofReal (combDensity N (fun J => pts J * unit) √V (x - s) * exp (x - s)) = (ENNReal.ofReal unit)⁻¹ *
          terms L Set.univ (onGrid (-(x - s) - V / 2) V) 0 * .ofReal (exp (x - s)) := by
        rw [terms_onGrid hp _ V0, ENNReal.ofReal_mul hu.le, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hu) ENNReal.ofReal_ne_top, one_mul,
          ENNReal.ofReal_mul (combDensity_nonneg ..)]
        simp
      simp only [this]
      exact ((measurable_terms L _ (fun n => by unfold onGrid gaussianPDFReal; fun_prop) 0).const_mul _).mul (by fun_prop)
    have main : ∫⁻ θ, .ofReal (exp (-∑ i, θ i)) * terms L Set.univ (onGrid (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24 - V / 2) V) v ∂Measure.pi ν =
        .ofReal (unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e)) := by
      rw [hl, show unit * level (fun J => pts J * unit) * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e) =
        unit * exp (-x) * (level (fun J => pts J * unit) * (1 + e)) by rw [hx, neg_sub]; ring, ENNReal.ofReal_mul (by positivity), ← e3, lintegral_map md ms,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun θ => ?_
      rw [terms_onGrid hp _ V0, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        show v * unit - (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24) = x - ∑ i, θ i by rw [hx]; ring, show -∑ i, θ i = -x + (x - ∑ i, θ i) by ring, exp_add]
      congr 1; ring
    have hk : ((1 + 2⁻¹ ^ 200) ^ (2 * Fintype.card ι) : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (Grid.factor_eq ▸ ENNReal.ofReal_ne_top)
    rw [funext (sumMass_untilted ν), terms_lintegral L _ _ fun n => mw.fun_mul (measurable_sumMass n), ← main]
    simp only [terms_mul]
    constructor <;> rw [← lintegral_const_mul' _ _ hk] <;> refine lintegral_mono fun θ => ?_ <;> rw [mul_left_comm]
    exacts [mul_le_mul_right (terms_le (fun n => (near θ n).1) v) _, mul_le_mul_right (terms_le (fun n => (near θ n).2) v) _]

end Glaze.Game.Joined.Rip
