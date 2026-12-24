import MoulinCores.Statement.Normal
import MoulinCores.Proof.Moment.One
import MoulinCores.Proof.Table.Tilt

/-! # From sums over the integers to integrals, by a mean over offsets -/
noncomputable section
namespace MoulinCores.Normal
open Common Common.Gauss Finset Real MeasureTheory Moment
open scoped ENNReal
set_option exponentiation.threshold 300

theorem lintegral_prod : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ z : Fin n → ℝ, ∏ i, f i (z i) = ∏ i, ∫⁻ t, f i t
  | 0, f, _ => by simp [volume_pi, Measure.pi_of_empty]
  | n + 1, f, h => by
    have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succ, ← lintegral_prod n _ fun i => h i.succ,
      ← lintegral_prod_mul (g := fun z : Fin n → ℝ => ∏ i, f i.succ (z i)) (h 0).aemeasurable
        (Finset.measurable_prod _ fun (i : Fin n) _ => (h i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun z => ?_
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ, Fin.insertNthEquiv]

/-- An integral over the line is a mean over offsets of sums over the integers. -/
theorem lintegral_le_of_sums {F : ℝ → ℝ≥0∞} (hF : Measurable F) {B : ℝ≥0∞} (h : ∀ t, ∑' z : ℤ, F (z + t) ≤ B) : ∫⁻ w, F w ≤ B := by
  have e (z : ℤ) : ∫⁻ w in Set.Ico (z : ℝ) (z + 1), F w = ∫⁻ t in Set.Ico (0 : ℝ) 1, F (z + t) := by
    rw [← (measurePreserving_add_left volume (z : ℝ)).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft _)]
    congr 2; ext t; simp
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ, lintegral_iUnion (fun _ => measurableSet_Ico) (Set.pairwise_disjoint_Ico_intCast ℝ)]
  simp only [e]
  rw [← lintegral_tsum (f := fun (z : ℤ) (t : ℝ) => F (z + t)) fun z => (hF.comp (measurable_const_add _)).aemeasurable]
  refine (lintegral_mono h).trans ?_
  simp

section
variable (k : ℕ) (n : ℤ)
/-- The tilted density at one place. -/
def tiltOn (w : ℝ) : ℝ := ∑ x ∈ Icc (-28 : ℤ) 28, mass x * (exp (ratioAt k n x) * Smoothing.density √(smoothing k) (w - n - stepSize k * x))
theorem continuous_tiltOn : Continuous (tiltOn k n) := by unfold tiltOn Smoothing.density; fun_prop
variable {k} (hk : Scale k)
include hk
theorem density_pos (t : ℝ) : 0 < Smoothing.density √(smoothing k) t := by
  have := width_ge hk; unfold Smoothing.density; positivity
theorem tiltOn_eq (w : ℝ) : let m := 90 / 107 * (w / stepSize k)
    tiltOn k n w = exp (-(107 / 1620 * m ^ 2)) * ripple (m - n / stepSize k) / (√(smoothing k) * √(2 * π)) := by
  intro m
  have s := step_pos hk
  simp only [tiltOn, ripple, mul_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Smoothing.density, ← mul_div_assoc, ← mul_div_assoc, wt, bell, mul_assoc (mass x), mul_left_comm (exp _) (mass x), ← exp_add, ← exp_add,
    ← exp_add]
  congr 3
  rw [sq_sqrt (by unfold smoothing; positivity), smoothing, ratioAt]
  simp only [m]; field_simp; ring
theorem tiltOn_pos (w : ℝ) : 0 < tiltOn k n w := by
  have := width_ge hk; have := ripple_pos (90 / 107 * (w / stepSize k) - n / stepSize k)
  rw [tiltOn_eq n hk]; positivity
theorem tiltOn_mem (z : ℤ) (t : ℝ) : (1 - delta 3) * tilt k n (-t) z ≤ tiltOn k n (z + t) ∧ tiltOn k n (z + t) ≤ (1 + delta 3) * tilt k n (-t) z := by
  have w := width_ge hk
  have d := delta_lt_one (a := 3) (by norm_num)
  have d0 := delta_nonneg 3
  have θ0 : 0 < √(smoothing k) * √(2 * π) := mul_pos (by linarith) (by positivity)
  obtain ⟨a, b⟩ := tilt_mem n (-t) hk z
  rw [sub_neg_eq_add] at a b
  rw [tiltOn_eq n hk]
  generalize exp _ * ripple _ = B at a b ⊢
  rw [← div_div, div_le_iff₀ (by linarith)] at a
  rw [← div_div, le_div_iff₀ (by linarith)] at b
  exact ⟨by linarith, by linarith⟩
theorem mean_density (w : ℝ) : (mean entry fun x => .ofReal (exp (ratioAt k n x)) *
    .ofReal (Smoothing.density √(smoothing k) (w - n - stepSize k * x))) = .ofReal (tiltOn k n w) := by
  rw [tiltOn, ← mean_entry_Icc _ fun x => mul_nonneg (exp_pos _).le (density_pos hk _).le]
  simp only [ENNReal.ofReal_mul (exp_pos _).le]
end

/-- The two normalising factors, to a power of at most 1,024. -/
theorem factor_le {α : ℝ} (h2 : 2 ≤ α) (h1 : α ≤ 1024) : (1 + delta 3) ^ α / (1 - delta 3) ^ (α - 1) ≤ 1 + 1 / 2 ^ 200 := by
  have d := delta_small
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 2 := d.trans (by norm_num)
  have a : (1 + delta 3) ^ α ≤ exp (delta 3 * α) := by
    rw [exp_mul]; exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp (delta 3)]) (by linarith)
  have b : exp (-(2 * delta 3) * (α - 1)) ≤ (1 - delta 3) ^ (α - 1) := by
    rw [exp_mul]
    refine rpow_le_rpow (exp_pos _).le ?_ (by linarith)
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [add_one_le_exp (2 * delta 3)]
  have x0 : 0 ≤ delta 3 * α + 2 * delta 3 * (α - 1) := by have : 0 ≤ α - 1 := by linarith
                                                          positivity
  have x1 : delta 3 * α + 2 * delta 3 * (α - 1) ≤ 1 / 2 ^ 201 := by
    calc _ ≤ delta 3 * 3072 := by nlinarith
      _ ≤ 1 / 2 ^ 255 * 3072 := by gcongr
      _ ≤ _ := by norm_num
  calc _ ≤ exp (delta 3 * α) / exp (-(2 * delta 3) * (α - 1)) := div_le_div₀ (exp_pos _).le a (exp_pos _) b
    _ = exp (delta 3 * α + 2 * delta 3 * (α - 1)) := by rw [← exp_sub]; congr 1; ring
    _ ≤ _ := by
      have := (abs_le.1 (abs_exp_sub_one_le (x := delta 3 * α + 2 * delta 3 * (α - 1)) (by rw [abs_of_nonneg x0]; exact x1.trans (by norm_num)))).2
      rw [abs_of_nonneg x0] at this
      have e : (1 : ℝ) / 2 ^ 200 = 2 * (1 / 2 ^ 201) := by norm_num
      linarith

/-- The integrand at one place. -/
def termOn (k : ℕ) (n : ℤ) (α w : ℝ) : ℝ≥0∞ := .ofReal (tiltOn k 0 w) * (ENNReal.ofReal (tiltOn k n w) / .ofReal (tiltOn k 0 w)) ^ α
theorem measurable_termOn (k : ℕ) (n : ℤ) (α : ℝ) : Measurable (termOn k n α) := by
  have a := (continuous_tiltOn k n).measurable.ennreal_ofReal
  have b := (continuous_tiltOn k 0).measurable.ennreal_ofReal
  exact b.mul ((a.div b).pow_const α)

theorem onePlace_real {k : ℕ} {n : ℤ} {α : ℝ} (hk : Scale k) (hn : |n| ≤ 196) (h2 : 2 ≤ α) (h1 : α ≤ 1024) :
    ∫⁻ w, termOn k n α w ≤ .ofReal (1 + 1 / 2 ^ 200) *
      .ofReal (1 + α * (totalAt k n - 1) + (α * n / stepSize k) ^ 2 * (0.3638 / 2 ^ 71)) := by
  refine lintegral_le_of_sums (measurable_termOn k n α) fun t => le_trans ?_ (mul_le_mul_right (onePlace k n (-t) α hk hn h2 h1) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have d := delta_lt_one (a := 3) (by norm_num)
  have d0 := delta_nonneg 3
  have T := tiltOn_pos n hk (z + t); have P := tiltOn_pos 0 hk (z + t)
  have a := (tiltOn_mem n hk z t).2; have b := (tiltOn_mem 0 hk z t).1; have b' := (tiltOn_mem 0 hk z t).2
  have T' : 0 < tilt k n (-t) z := pos_of_mul_pos_right (a := 1 + delta 3) (T.trans_le a) (by linarith)
  have P' : 0 < tilt k 0 (-t) z := pos_of_mul_pos_right (a := 1 + delta 3) (P.trans_le b') (by linarith)
  rw [termOn, tiltedAt_eq n _ hk, plainAt_eq _ hk, ← ENNReal.ofReal_div_of_pos P, ENNReal.ofReal_rpow_of_pos (div_pos T P),
    ENNReal.ofReal_rpow_of_pos T', ENNReal.ofReal_rpow_of_pos P', ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos P' _),
    ← ENNReal.ofReal_mul P.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : tiltOn k 0 (z + t) * (tiltOn k n (z + t) / tiltOn k 0 (z + t)) ^ α = tiltOn k n (z + t) ^ α / tiltOn k 0 (z + t) ^ (α - 1) := by
    have := rpow_pos_of_pos P α
    rw [div_rpow T.le P.le, rpow_sub_one P.ne']; field_simp
  have q : 0 < (1 - delta 3) * tilt k 0 (-t) z := mul_pos (by linarith) P'
  calc _ ≤ ((1 + delta 3) * tilt k n (-t) z) ^ α / ((1 - delta 3) * tilt k 0 (-t) z) ^ (α - 1) := by
        rw [e]
        exact div_le_div₀ (by positivity) (rpow_le_rpow T.le a (by linarith)) (rpow_pos_of_pos q _) (rpow_le_rpow q.le b (by linarith))
    _ = (1 + delta 3) ^ α / (1 - delta 3) ^ (α - 1) * (tilt k n (-t) z ^ α / tilt k 0 (-t) z ^ (α - 1)) := by
        rw [mul_rpow (by linarith) T'.le, mul_rpow (by linarith) P'.le, div_mul_div_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (factor_le h2 h1) (by positivity)

theorem lintegral_density {σ : ℝ} (hσ : 0 < σ) (c : ℝ) : ∫⁻ w, ENNReal.ofReal (Smoothing.density σ (w - c)) = 1 := by
  have v : (σ ^ 2).toNNReal ≠ 0 := by simpa using hσ.ne'
  rw [← ProbabilityTheory.lintegral_gaussianPDFReal_eq_one c v]
  refine lintegral_congr fun w => congrArg _ ?_
  rw [Smoothing.density, ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _), sqrt_mul (x := 2 * π) (by positivity) (σ ^ 2),
    sqrt_sq hσ.le]
  field_simp
theorem lintegral_plain {k : ℕ} (hk : Scale k) : ∫⁻ w, ENNReal.ofReal (tiltOn k 0 w) = 1 := by
  simp only [← mean_density 0 hk, ratioAt, Int.cast_zero, mul_zero, zero_pow two_ne_zero, add_zero, neg_zero, zero_div, exp_zero,
    ENNReal.ofReal_one, one_mul, sub_zero, mean]
  have m (x : ℤ) : Measurable fun w : ℝ => ENNReal.ofReal (Smoothing.density √(smoothing k) (w - stepSize k * x)) := by
    unfold Smoothing.density; fun_prop
  rw [lintegral_tsum fun x => ((m x).const_mul _).aemeasurable]
  simp only [lintegral_const_mul _ (m _), lintegral_density (show 0 < √(smoothing k) by linarith [width_ge hk]), mul_one, entry.tsum_coe]

theorem tilted_eq {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) (z : Vec 5 ℝ) :
    (mean table fun x => .ofReal (exp (logRatio k ν x)) * normalAt k x fun i => z i - ν i) = ∏ i, .ofReal (tiltOn k (ν i) (z i)) := by
  have e (x : Vec 5 ℤ) : (ENNReal.ofReal (exp (logRatio k ν x)) * normalAt k x fun i => z i - ν i) = ∏ i, .ofReal (exp (ratioAt k (ν i) (x i))) *
      .ofReal (Smoothing.density √(smoothing k) (z i - ν i - stepSize k * x i)) := by
    rw [tilt_prod, normalAt, ENNReal.ofReal_prod_of_nonneg fun i _ => (density_pos hk _).le, prod_mul_distrib]
  have e' := mean_table_prod fun i x => .ofReal (exp (ratioAt k (ν i) x)) * .ofReal (Smoothing.density √(smoothing k) (z i - ν i - stepSize k * x))
  rw [funext e, e']
  exact prod_congr rfl fun i _ => mean_density _ hk _
theorem plain_eq {k : ℕ} (hk : Scale k) (z : Vec 5 ℝ) : plainDensity k z = ∏ i, .ofReal (tiltOn k 0 (z i)) := by
  simpa [plainDensity, logRatio] using tilted_eq hk 0 z
theorem term_eq {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) {α : ℝ} (hα : 0 ≤ α) (z : Vec 5 ℝ) :
    plainDensity k z * densityRatio k ν z ^ α = ∏ i, termOn k (ν i) α (z i) := by
  rw [densityRatio, tilted_eq hk, plain_eq hk, prod_div_of_ne_top _ _ _ fun _ => ENNReal.ofReal_ne_top, ← ENNReal.prod_rpow_of_nonneg hα,
    ← prod_mul_distrib]
  rfl

end MoulinCores.Normal

namespace MoulinCores
open Common Finset Real MeasureTheory Moment Normal
set_option exponentiation.threshold 300

theorem normalNoise : NormalNoise := by
  intro k ν α hk hν h2 h1
  simp only [term_eq hk ν (show 0 ≤ α by linarith)]
  refine ⟨?_, Finset.measurable_prod _ fun i _ => (measurable_termOn k (ν i) α).comp (measurable_pi_apply i), ?_⟩
  · simp only [plain_eq hk]
    rw [Normal.lintegral_prod _ (fun _ w => .ofReal (tiltOn k 0 w)) fun _ => (continuous_tiltOn k 0).measurable.ennreal_ofReal]
    simp [lintegral_plain hk]
  have ha (i) : |totalAt k (ν i) - 1| ≤ 1 / 2 ^ 69 := by
    rw [← tiltTotal_single k (ν i) i]
    exact (tiltTotal_near hk (short_single (abs_le_of_short hν i) i)).trans (Tests.bits_le 69 (by norm_num))
  have hψ (i) : 0 ≤ (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) := by positivity
  have hΔ := le_stepSize hk
  have hs : ∑ i, (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) ≤ α ^ 2 * (0.000618 / 2 ^ 71) := by
    have e : ∑ i, (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) =
        α ^ 2 * ((∑ i, (ν i : ℝ) ^ 2) / stepSize k ^ 2 * (0.3638 / 2 ^ 71)) := by
      rw [sum_div, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have hn : ∑ i, (ν i : ℝ) ^ 2 ≤ 843 ^ 2 := by exact_mod_cast hν.1
    have : (∑ i, (ν i : ℝ) ^ 2) / stepSize k ^ 2 ≤ 843 ^ 2 / 20460 ^ 2 := by gcongr
    rw [e]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (sq_nonneg _)
  have α2 : 4 ≤ α ^ 2 ∧ α ^ 2 ≤ 2 ^ 20 := ⟨by nlinarith, by nlinarith⟩
  have small (i) : (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) ≤ 1 / 2 :=
    ((single_le_sum (fun j _ => hψ j) (mem_univ i)).trans hs).trans (by nlinarith [α2.2])
  have key := prod_le (ψ := fun i => (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) + 2 / 2 ^ 200) h2 h1 ha
    (fun i => by have := hψ i; positivity) (by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((5 * 256 : ℕ) : ℝ) * (2 / 2 ^ 200) ≤ 4 * (0.000002 / 2 ^ 71) := by norm_num
      nlinarith [α2.1])
  simp only [add_sub_cancel] at key
  rw [Normal.lintegral_prod _ _ fun i => measurable_termOn k (ν i) α]
  have one (i) : ∫⁻ w, termOn k (ν i) α w ≤
      .ofReal (1 + α * (totalAt k (ν i) - 1) + ((α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) + 2 / 2 ^ 200)) := by
    refine (onePlace_real hk (abs_le_of_short hν i) h2 h1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := (abs_le.1 (ha i)).2
    have b : α * (totalAt k (ν i) - 1) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left a (by linarith)).trans (by nlinarith)
    have := small i
    nlinarith
  refine (prod_le_prod' fun i _ => one i).trans ?_
  have nn (i) : 0 ≤ 1 + α * (totalAt k (ν i) - 1) + ((α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) + 2 / 2 ^ 200) := by
    have := (abs_le.1 (ha i)).1; have := hψ i; have : (0 : ℝ) ≤ 2 / 2 ^ 200 := by positivity
    nlinarith
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => nn i, Moment.tiltTotal_eq]
  exact ENNReal.ofReal_le_ofReal (key.trans (by gcongr; exact le_bits_moment))

end MoulinCores
