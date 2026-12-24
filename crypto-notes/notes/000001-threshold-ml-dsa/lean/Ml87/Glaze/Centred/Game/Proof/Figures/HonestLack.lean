import Ml87.Glaze.Centred.Game.Proof.Figures.HonestWrap
import Ml87.Glaze.Centred.Game.Proof.Figures.SphereTails
-- A copy of `Glaze.Centred.Game.Proof.Figures.HonestLack` at the constants of ML-DSA-87.
/-! # The mass of the lack on the grid -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Prem Prem.Grid
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Pingo.Scores (tail)
open Pingo.Scores.Proof (tail_anti)

namespace Honest
variable (ρ : Row) {h : ℕ}

theorem atom_eq (K : ℤ) (J : Fin 128) : ((K * (3 * 2 ^ 37) + combIntegers.getD J 0 : ℤ) : ℝ) * unit = K * log 2 + combTable J := by
  rw [log_two_eq, combTable]; push_cast; ring
theorem sum_share (w c : ℝ≥0∞) : ∑ _J : Fin 128, w / 128 * c = w * c := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat, ENNReal.mul_div_cancel (by simp) (by simp)]

/-! ## The terms `K < 0` -/
theorem low_part (h1 : 1 ≤ h) (h7 : h ≤ 9) (hi : ℤ) : ∑' v, terms (Set.Iio 0) (uncut ρ h) v * ind (ρ.start - hi ≤ v) ≤
    (1 + 2⁻¹ ^ 200) ^ 20 * .ofReal (lackLow 128 combTable √(spread ρ h) (ρ.level / 1000) (hi * unit + 1 / 10 ^ 10)) := by
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have h7' : (h : ℝ) ≤ 9 := by exact_mod_cast h7
  have V : r2 ≤ spread ρ h := by unfold spread; nlinarith [r2_le, r2_pos, sq_nonneg ρ.B]
  rw [tsum_terms, ← Glaze.Proof.low_mass (by norm_num) combFigures'.2.1, ← lintegral_indicator_one measurableSet_Ici,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_Ici), tablePart, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun K => ?_
  rw [tsum_fintype, mul_sum]
  refine sum_le_sum fun J _ => ?_
  rw [mul_left_comm (_ ^ 20), ENNReal.ofReal_div_of_pos (by norm_num), ofReal_two_zpow, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
  refine mul_le_mul_right ?_ _
  simp only [← sub_le_iff_le_add]
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (uncut_le ρ h1 n) _).trans ?_
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (tail_onGrid _ V _) _).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul' (pow_le_pow_right₀ le_self_add (by omega)) ?_
  rw [dither, sq_sqrt (r2_pos.le.trans V), ← gaussianReal_map_add_const, Measure.map_apply (by fun_prop) measurableSet_Ici,
    ← lintegral_indicator_one (measurableSet_Ici.preimage (by fun_prop))]
  refine lintegral_mono fun y => ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Ici, Pi.one_apply]
  split_ifs with a b
  · exact le_rfl
  · refine (b ?_).elim
    obtain ⟨u1, u2⟩ := unit_near
    have s := (units_near (ρ.level / 1000)).1
    have u3 : h * (unit ^ 2 / 24) ≤ 9 * (unit / 24) := mul_le_mul h7' (by nlinarith) (by positivity) (by norm_num)
    rw [Int.cast_sub, Int.cast_sub, sub_mul, sub_mul, sub_mul, atom_eq, Row.start] at a
    linarith
  all_goals exact zero_le

/-! ## The terms `K ≥ n` -/
theorem mgf_uncut (h7 : h ≤ 9) {lam : ℝ} (l0 : 0 ≤ lam) :
    ∑' n, uncut ρ h n * weigh (-lam) n ≤ (1 + 2⁻¹ ^ 200) ^ 20 * .ofReal (exp (spread ρ h * (lam ^ 2 + lam) / 2)) := by
  have e : ∑' n, uncut ρ h n * weigh (-lam) n = mean ((freeSum ρ (chiLaw 257) h).map (·.1)) (weigh (-lam)) := by simp only [mean, uncut]
  rw [e, mean_map, mgf_freeSum]
  refine (pow_le_pow_left' (mgf_chi ρ.B _) h).trans ?_
  rw [mul_pow, ← pow_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  refine mul_le_mul' (pow_le_pow_right₀ le_self_add (by omega)) (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have : 0 ≤ h * (lam * (unit ^ 2 / 24)) := by positivity
  rw [spread]; linarith
theorem ind_below (lo n : ℤ) {lam : ℝ} (l0 : 0 ≤ lam) {x : ℤ} (k : ρ.chain * (3 * 2 ^ 37) ≤ x) : ind (n + x < ρ.start + Row.window - lo) ≤
    .ofReal (exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10 - lo * unit))) * weigh (-lam) n := ind_le fun a => by
  rw [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_mul lam, ← mul_neg lam, ← mul_add]
  refine ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg l0 ?_))
  have b : (n + ρ.chain * (3 * 2 ^ 37) : ℝ) ≤ ρ.start + Row.window - lo := by
    exact_mod_cast (by omega : n + (ρ.chain : ℤ) * (3 * 2 ^ 37) ≤ ρ.start + Row.window - lo)
  have b := mul_le_mul_of_nonneg_right b unit_mem.1.le
  have s := (units_near (ρ.level / 1000)).2
  have w := (units_near 3.5).2
  rw [Row.start, Row.window] at b
  rw [log_two_eq]
  linarith [unit_near.2]
theorem high_part (h7 : h ≤ 9) (lo : ℤ) {lam : ℝ} (l0 : 0 ≤ lam) :
    ∑' v, terms (Set.Ici ρ.chain) (uncut ρ h) v * ind (v < ρ.start + Row.window - lo) ≤ (1 + 2⁻¹ ^ 200) ^ 20 * .ofReal (2⁻¹ ^ ρ.chain *
      exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10 - lo * unit) + spread ρ h * (lam ^ 2 + lam) / 2)) := by
  rw [tsum_terms]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun K => ∑ _J : Fin 128, 2 ^ (-(K.1 + 1)) / 128 *
    (.ofReal (exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10 - lo * unit))) * ∑' n, uncut ρ h n * weigh (-lam) n))
    fun K => sum_le_sum fun J _ => mul_le_mul_right ?_ _) ?_
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => (mul_le_mul_right (ind_below ρ lo n l0 ?_) _).trans_eq (mul_left_comm ..)
    have := Set.mem_Ici.1 K.2; have := (comb_mem J).1
    omega
  · simp only [sum_share]
    rw [ENNReal.tsum_mul_right, tsum_halves, ← ofReal_two_zpow, zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_mul (by positivity),
      exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm (_ ^ 20), mul_left_comm (_ ^ 20)]
    exact mul_le_mul_right (mul_le_mul_right (mgf_uncut ρ h7 l0) _) _

/-! ## The tail of the coin -/
theorem comb_count : ∀ J : Fin 128, let x : ℚ := combIntegers.getD J 0 * 168111 / 10 ^ 17
    ((#{j : Fin 128 | combIntegers.getD J 0 ≤ combIntegers.getD j 0} : ℕ) + 128) *
      (∑ m ∈ range 8, x ^ m / m.factorial + x ^ 8 * 9 / (40320 * 8)) ≤ 257152 / 1000 := by
  decide +kernel
theorem count_exp {y : ℤ} (y1 : y < 3 * 2 ^ 37) :
    ((#{j : Fin 128 | y ≤ combIntegers.getD j 0} : ℕ) + 128) * exp (y * unit) ≤ 257152 / 1000 := by
  rcases ({j : Fin 128 | y ≤ combIntegers.getD j 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : exp (y * unit) ≤ 2 := by
      rw [← exp_log two_pos, log_two_eq]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast y1.le) unit_mem.1.le)
    rw [e, card_empty]; push_cast; linarith
  obtain ⟨J, hJ, least⟩ := exists_min_image _ (fun j : Fin 128 => combIntegers.getD j 0) e
  have yJ := (mem_filter.1 hJ).2
  have sub : #{j : Fin 128 | y ≤ combIntegers.getD j 0} ≤ #{j : Fin 128 | combIntegers.getD J 0 ≤ combIntegers.getD j 0} :=
    card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, least j hj⟩
  have c := (Rat.cast_le (K := ℝ)).2 (comb_count J)
  have m : (combIntegers.getD J 0 : ℝ) < 3 * 2 ^ 37 := by exact_mod_cast (comb_mem J).2
  have yJ : (y : ℝ) ≤ combIntegers.getD J 0 := by exact_mod_cast yJ
  push_cast at c
  generalize combIntegers.getD J 0 = k at c m yJ sub
  have b := Real.exp_bound' (x := k * 168111 / 10 ^ 17) (by positivity) (by linarith) (n := 8) (by norm_num)
  refine le_trans (mul_le_mul (by gcongr) ((exp_le_exp.2 ?_).trans (b.trans_eq ?_)) (exp_pos _).le (by positivity)) c
  · nlinarith [unit_near.2, unit_mem.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · norm_num [Nat.factorial]
/-- The coin exceeds `x` nats with a chance of at most `1.0045 e^{-x}`. -/
theorem comb_tail (I : Set ℤ) (t : ℤ) : ∑' K : I, ∑ J : Fin 128, 2 ^ (-(K.1 + 1)) / 128 *
    ind (t ≤ K.1 * (3 * 2 ^ 37) + combIntegers.getD J 0) ≤ .ofReal (1.0045 * exp (-(t * unit))) := by
  obtain ⟨k, y, y0, y1, rfl⟩ : ∃ k y : ℤ, 0 ≤ y ∧ y < 3 * 2 ^ 37 ∧ t = k * (3 * 2 ^ 37) + y :=
    ⟨t / (3 * 2 ^ 37), t % (3 * 2 ^ 37), by omega, by omega, by omega⟩
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun K : ℤ => ∑ J : Fin 128, 2 ^ (-(K + 1)) / 128 *
    ind (k * (3 * 2 ^ 37) + y ≤ K * (3 * 2 ^ 37) + combIntegers.getD J 0)).trans ((ENNReal.tsum_le_tsum (g := fun K =>
      (if K = k then (2 : ℝ≥0∞) ^ (-(k + 1)) / 128 * (#{j : Fin 128 | y ≤ combIntegers.getD j 0} : ℕ) else 0) +
        (Set.Ici (k + 1)).indicator (fun K => 2 ^ (-(K + 1))) K) fun K => ?_).trans ?_)
  · rcases lt_trichotomy K k with a | rfl | a
    · refine (sum_eq_zero fun J _ => ?_).trans_le zero_le
      rw [ind_neg (by have := comb_mem J; omega), mul_zero]
    · refine le_add_right (le_of_eq ?_)
      simp only [if_true, add_le_add_iff_left, ← mul_sum, ind, sum_boole]
    · refine le_add_left ?_
      rw [Set.indicator_of_mem (Set.mem_Ici.2 (by omega))]
      exact (sum_le_sum fun J _ => mul_le_mul_right (ind_le_one _) _).trans_eq ((sum_share ..).trans (mul_one _))
  · rw [ENNReal.tsum_add, tsum_ite_eq, ← _root_.tsum_subtype, tsum_halves, ← ofReal_two_zpow, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : exp (-(((k * (3 * 2 ^ 37) + y : ℤ) : ℝ) * unit)) = 2 ^ (-(k + 1)) * 2 / exp (y * unit) := by
      rw [← zpow_add_one₀ two_ne_zero, ← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, ← exp_sub, log_two_eq]
      congr 1; push_cast; ring
    have p : (0 : ℝ) < 2 ^ (-(k + 1)) := by positivity
    rw [e, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (count_exp y1) p.le]

/-! ## A radius beyond the ends -/
theorem exp_neg_le (k : ℕ) : exp (-k) ≤ 0.368 ^ k := by
  rw [exp_neg, ← exp_one_pow, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le)) _
set_option exponentiation.threshold 300 in
theorem end_le : endAt 0 ≤ 17 := not_lt.1 fun c => by
  have a := chi_tail 256 (a := 16 / 17) (c := (16 : ℕ)) (by norm_num) (measurableSet_Ioi (a := 17)) fun r hr r0 => by
    have : 17 < r := hr
    push_cast; nlinarith
  have b : tail 257 17 ≤ 0.368 ^ 16 * (16 / 17)⁻¹ ^ 257 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_neg_le 16) (by positivity))))
  have d : (0.368 : ℝ) ^ 16 * (16 / 17)⁻¹ ^ 257 < 1 - levelAt 0 := by norm_num [levelAt]
  linarith [tail_anti (n := 257) (by norm_num) c.le, (end_spec 0).2]
theorem chi_low : chiLaw 257 (Set.Iic (endAt 0)) = .ofReal (2⁻¹ ^ 78) := by
  rw [← ofReal_measureReal, chi_Iic, (end_spec 0).2, levelAt, if_pos rfl, sub_sub_cancel]
theorem chi_high : chiLaw 257 (Set.Ici (endAt 63)) = .ofReal (2⁻¹ ^ 78) := by
  have := chi_nullSingleton 257
  rw [← measure_congr Ioi_ae_eq_Ici, ← ofReal_measureReal, ← tail, (end_spec 63).2]
  norm_num [levelAt]
set_option exponentiation.threshold 300 in
theorem radial {B : ℝ} (hB : B ^ 2 ≤ 0.129 ^ 2) : ∫⁻ r in (Set.Ico (endAt 0) (endAt 63))ᶜ, .ofReal (exp ((r * B) ^ 2 / 514 - B ^ 2 / 2)) ∂chiLaw 257 ≤
    .ofReal (2.02 * 2⁻¹ ^ 78) := by
  rw [← lintegral_indicator measurableSet_Ico.compl]
  refine (lintegral_mono_ae (g := fun r => (Set.Iic (endAt 0)).indicator (fun _ => .ofReal 1.0016) r +
    (Set.Ici (endAt 63)).indicator (fun _ => .ofReal 1.0183) r +
    .ofReal (exp (-(173 : ℕ))) * .ofReal (exp ((1 - (2 / 3) ^ 2) * r ^ 2 / 2))) ((Pingo.Scores.Proof.chi_ae_pos _).mono fun r r0 => ?_)).trans ?_
  · have B0 := sq_nonneg B
    have small {x c : ℝ} (a : (r * B) ^ 2 / 514 - B ^ 2 / 2 ≤ x) (x0 : 0 ≤ x) (x1 : x < 1) (b : 1 / (1 - x) ≤ c) :
        ENNReal.ofReal (exp ((r * B) ^ 2 / 514 - B ^ 2 / 2)) ≤ .ofReal c :=
      ENNReal.ofReal_le_ofReal ((exp_le_exp.2 a).trans ((Real.exp_bound_div_one_sub_of_interval x0 x1).trans b))
    by_cases m : r ∈ (Set.Ico (endAt 0) (endAt 63))ᶜ
    swap
    · rw [Set.indicator_of_notMem m]; exact zero_le
    rw [Set.indicator_of_mem m]
    rcases not_and_or.1 m with a | a
    · have a := (not_le.1 a).le
      have : r ^ 2 ≤ 17 ^ 2 := pow_le_pow_left₀ r0.le (a.trans end_le) 2
      rw [Set.indicator_of_mem (Set.mem_Iic.2 a)]
      exact le_add_right (le_add_right (small (x := 0.001555) (by nlinarith) (by norm_num) (by norm_num) (by norm_num)))
    rcases le_total r 25 with b | b
    · have : r ^ 2 ≤ 25 ^ 2 := pow_le_pow_left₀ r0.le b 2
      rw [Set.indicator_of_mem (Set.mem_Ici.2 (not_lt.1 a))]
      exact le_add_right (le_add_left (small (x := 0.0179) (by nlinarith) (by norm_num) (by norm_num) (by norm_num)))
    · have : 25 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) b 2
      refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      push_cast; nlinarith
  · rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator_const measurableSet_Iic, lintegral_indicator_const measurableSet_Ici, chi_low, chi_high,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, chi_moment 256 (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (exp_neg_le 173) (by positivity))).trans (by norm_num))
theorem sphere_exp (hs : SphereMgf) (t y : ℝ) : ∫⁻ u, .ofReal (exp (-(t * u 0) - y)) ∂sphereLaw 257 ≤ .ofReal (exp (t ^ 2 / 514 - y)) := by
  have e (u : Vec 257) : ⟪(EuclideanSpace.single 0 (-t) : Vec 257), u⟫ = -(t * u 0) := by simp [EuclideanSpace.inner_single_left]
  have i : Integrable (fun u : Vec 257 => exp (-(t * u 0))) (sphereLaw 257) :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (exp |t|) ((sphereLaw_ae_norm 257).mono fun u hu => by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp, ← e]
      simpa [hu] using real_inner_le_norm (EuclideanSpace.single 0 (-t) : Vec 257) u)
  have := hs (EuclideanSpace.single 0 (-t))
  simp only [e, EuclideanSpace.norm_single, norm_neg, Real.norm_eq_abs, sq_abs] at this
  simp only [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => (exp_pos _).le)]
  gcongr
/-- One score with a radius beyond the ends. -/
theorem beyond_one (hs : SphereMgf) {B : ℝ} (hB : B ^ 2 ≤ 0.129 ^ 2) :
    ∑' n, freeMass B ((chiLaw 257).restrict (radii true)) n * weigh 1 n ≤ .ofReal (1.00001 * (2.02 * 2⁻¹ ^ 78)) := by
  simp only [freeMass, ← lintegral_mul_const _ (Extra.measurable_joint B _)]
  rw [← lintegral_tsum fun n => ((Extra.measurable_joint B n).mul_const _).aemeasurable, ENNReal.ofReal_mul (by norm_num)]
  refine (lintegral_mono (g := fun p => .ofReal 1.00001 * .ofReal (exp (-(p.1 * B * p.2 0) - B ^ 2 / 2))) fun p => ?_).trans ?_
  · refine (mgf_of_le r2_le (fun n => (dithered_within _ n).1) 1).trans (le_trans (le_of_eq ?_)
      ((factor_exp (s := 1) (by norm_num) _).trans_eq (ENNReal.ofReal_mul (by norm_num))))
    congr 3
    unfold r2 s2; ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), radii_true]
    exact mul_le_mul_right ((lintegral_mono fun r => sphere_exp hs (r * B) _).trans (radial hB)) _
theorem mgf_beyond (hs : SphereMgf) (hB : ρ.B ^ 2 ≤ 0.129 ^ 2) (h7 : h ≤ 9) :
    ∑' n, beyond ρ h n * weigh 1 n ≤ .ofReal (h * (1.0001 * (2.02 * 2⁻¹ ^ 78))) := by
  simp only [beyond]
  rw [← mean_ind_snd, freeSum, mean_map]
  refine (mean_mono _ (g' := fun n => ∑ i, ∏ j, (if j = i then ind ((n j).2 = true) else 1) * weigh 1 (n j).1) fun n _ => ?_).trans ?_
  · simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, ← sum_mul, weigh_sum, decide_eq_true_eq]
    refine mul_le_mul_left ?_ _
    simpa using ind_exists_mem_le univ fun i => (n i).2 = true
  rw [mean_sum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [Gauss.mean_each_prod (f := fun j (x : ℤ × Bool) => (if j = i then ind (x.2 = true) else 1) * weigh 1 x.1)]
  refine (prod_le_prod' (g := fun j => (if j = i then .ofReal (2.02 * 2⁻¹ ^ 78) else 1) * .ofReal 1.00001) fun j _ => ?_).trans ?_
  · split_ifs
    · rw [mean_ind_snd, mul_comm, ← ENNReal.ofReal_mul (by norm_num)]
      simpa only [freeScore_apply] using beyond_one hs hB
    · simp only [one_mul]
      rw [mean_freeScore]
      simpa using (mgf_chi ρ.B 1).trans (factor_exp (by norm_num) _)
  · rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _), prod_const, card_univ, Fintype.card_fin, mul_comm,
      ← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (p := 1.0001) (by norm_num)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num) h7).trans (by norm_num))) _
theorem cut_part (hs : SphereMgf) (hB : ρ.B ^ 2 ≤ 0.129 ^ 2) (h7 : h ≤ 9) (I : Set ℤ) (hi : ℤ) :
    ∑' v, terms I (beyond ρ h) v * ind (ρ.start - hi ≤ v) ≤ .ofReal (2.03 * 2⁻¹ ^ 78 * h * exp (hi * unit - ρ.level / 1000)) := by
  rw [tsum_terms']
  refine (ENNReal.tsum_le_tsum (g := fun n => .ofReal (1.0045 * exp ((hi - ρ.start) * unit)) * (beyond ρ h n * weigh 1 n))
    fun n => ?_).trans ?_
  · simp only [← sub_le_iff_le_add' (b := n)]
    refine (mul_le_mul_right (comb_tail I _) _).trans_eq ?_
    rw [mul_left_comm, weigh, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
    congr 4
    push_cast; ring
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (mgf_beyond ρ hs hB h7) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : exp ((hi - ρ.start) * unit) ≤ exp (hi * unit - ρ.level / 1000) * 1.0001 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Real.exp_bound_div_one_sub_of_interval (x := 1 / 10 ^ 5) (by norm_num)
      (by norm_num)).trans (by norm_num)) (exp_pos _).le)
    rw [← exp_add, exp_le_exp, Row.start]
    linarith [(units_near (ρ.level / 1000)).1, unit_near.2]
  have p : (0 : ℝ) ≤ h * 2⁻¹ ^ 78 := by positivity
  have q := mul_nonneg p (exp_pos (hi * unit - ρ.level / 1000)).le
  nlinarith [mul_le_mul_of_nonneg_left a p]

end Honest
open Honest

theorem lackMass_of (hs : SphereMgf) : LackMass := by
  intro ρ hρ h hi lo lam h1 h7 l0
  have B := (rowFacts hρ).B
  have k : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) ^ 20 ≤ .ofReal (1 + 2⁻¹ ^ 150) := by
    rw [factor_eq, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have l := Glaze.Proof.lackLow_nonneg (table := combTable) √(spread ρ h) (ρ.level / 1000) (hi * unit + 1 / 10 ^ 10)
  have e (v : ℤ) : Game.lack ρ h hi lo v = terms (Set.Iio 0) (uncut ρ h) v * ind (ρ.start - hi ≤ v) +
      terms (Set.Ico 0 ρ.chain) (beyond ρ h) v * ind (ρ.start - hi ≤ v) +
      terms (Set.Ici ρ.chain) (uncut ρ h) v * ind (v < ρ.start + Row.window - lo) := by
    rw [← add_mul, mul_ind, mul_ind, Game.lack]
  simp only [e, ENNReal.tsum_add]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (p := lackLow .. + _) (by positivity) (by positivity),
    ENNReal.ofReal_add l (by positivity), mul_add (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  exact add_le_add (add_le_add ((low_part ρ h1 h7 hi).trans (mul_le_mul_left k _))
    ((cut_part ρ hs (pow_le_pow_left₀ (by linarith) B.2 2) h7 _ hi).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))))) ((high_part ρ h7 lo l0).trans (mul_le_mul_left k _))
theorem lackMass : LackMass := lackMass_of sphereMgf

end Glaze.Game.Qty
