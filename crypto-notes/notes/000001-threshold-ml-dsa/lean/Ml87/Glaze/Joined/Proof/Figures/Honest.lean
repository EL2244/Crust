import Ml87.Glaze.Joined.Proof.Figures.Free
import Ml87.Glaze.Joined.Proof.Figures.Covered
import Ml87.Glaze.Joined.Proof.Figures.Program
-- A copy of `Glaze.Joined.Proof.Figures.Honest` at the constants of ML-DSA-87.
/-! # The honest scores on the grid: moments, tails, the lack and a wrap -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest JointTest.Proof Glaze.Game.Qty Glaze.Game.Qty.Honest Prem Prem.Grid
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
variable (L : Line) {h : ℕ}

/-! ## Masses -/
def scoreAt (p : ℝ × Vec 257) : ℝ := L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2
def massAt (ν : Measure ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ p, dithered (scoreAt L p) n ∂ν.prod (sphereLaw 257)
theorem measurable_scoreAt : Measurable (scoreAt L) := by unfold scoreAt; fun_prop
theorem freeScore_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) (b : Bool) : freeScore L ν (n, b) = massAt L (ν.restrict (radii b)) n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  have hS (b : Bool) : MeasurableSet (radii b ×ˢ (Set.univ : Set (Vec 257))) := by
    refine .prod ?_ .univ
    cases b
    · exact radii_false ▸ measurableSet_Ico
    · exact radii_true ▸ measurableSet_Ico.compl
  have e (x : ℤ × Bool) : (fun p : ℝ × Vec 257 => ((·, decide (p.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$> dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2)) x) =
      (radii x.2 ×ˢ Set.univ).indicator fun p : ℝ × Vec 257 => dithered (scoreAt L p) x.1 := funext fun p => by
    rw [map_pair_apply, Set.indicator_apply, mul_comm, mul_ind]
    simp only [radii, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true, scoreAt]
  rw [freeScore, mix_apply _ fun x => e x ▸ ((measurable_dither x.1).comp (measurable_scoreAt L)).indicator (hS _), e, lintegral_indicator (hS _), massAt,
    Measure.restrict_prod_eq_prod_univ]
theorem freeScore_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) : (freeScore L ν).map (·.1) n = massAt L ν n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  rw [map_fst_bool, freeScore_apply, freeScore_apply, massAt, massAt, ← lintegral_add_measure, ← Measure.add_prod, radii_false, radii_true,
    Measure.restrict_add_restrict_compl measurableSet_Ico, massAt]
theorem uncut_eq (v : ℤ) : uncut L h v = sumMass (fun _ : Fin h => massAt L (chiLaw 257)) v := by
  have := chiLaw_prob (n := 257) (by norm_num)
  rw [uncut, ← mean_ind_eq, mean_map, freeSum, mean_map, mean, Prem.tsum_pi_prod, sumMass]
  refine tsum_congr fun n => ?_
  simp only [each_apply, ← freeScore_fst, map_fst_bool, ENNReal.tsum_mul_right]
  rw [Subgaussian.tsum_pi (B := fun _ => Bool) fun i b => freeScore L (chiLaw 257) (n i, b), mul_ind]
  simp only [tsum_bool]
theorem massAt_chi (n : ℤ) : massAt L (chiLaw 257) n = ∫⁻ θ, dithered θ n ∂free L := (lintegral_map (measurable_dither n) (measurable_scoreAt L)).symm
theorem mgf_dithered (θ s : ℝ) : ∑' n, dithered θ n * weigh s n ≤ (1 + 2⁻¹ ^ 200) ^ 2 * .ofReal (exp (s * θ + s2 * (s ^ 2 - s) / 2 + s * (unit ^ 2 / 24))) := by
  refine (mgf_of_le r2_le (fun n => (dithered_within θ n).1) s).trans_eq ?_
  congr 3
  unfold r2 s2; ring
theorem tsum_lintegral {X : Type} [MeasurableSpace X] (μ : Measure X) {θ : X → ℝ} (m : Measurable θ) (g : ℤ → ℝ≥0∞) :
    ∑' n, (∫⁻ p, dithered (θ p) n ∂μ) * g n = ∫⁻ p, ∑' n, dithered (θ p) n * g n ∂μ := by
  rw [lintegral_tsum (f := fun n p => dithered (θ p) n * g n) fun n => (((measurable_dither n).comp m).mul_const _).aemeasurable]
  exact tsum_congr fun n => (lintegral_mul_const _ ((measurable_dither n).comp m)).symm
variable {L}
/-- One score with an uncut radius. -/
theorem mgf_chi (hL : L ∈ lines) {s : ℝ} (s0 : -100 ≤ s) : ∑' n, massAt L (chiLaw 257) n * weigh s n ≤
    (1 + 2⁻¹ ^ 200) ^ 2 * .ofReal (exp (logMgf L s + s2 * (s ^ 2 - s) / 2 + s * (unit ^ 2 / 24))) := by
  obtain ⟨t1, t2⟩ := (facts hL).t
  obtain ⟨i, m, -⟩ := transform L s (by linarith) (by nlinarith)
  simp only [massAt_chi]
  refine (tsum_lintegral _ measurable_id _).trans_le ((lintegral_mono fun θ => mgf_dithered θ s).trans ?_)
  simp only [add_assoc, exp_add (s * _), exp_add (logMgf ..), ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (factor_eq ▸ ENNReal.ofReal_ne_top)), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le)]
  gcongr
theorem mgf_freeSum (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℕ) (s : ℝ) : mean (freeSum L ν h) (fun x => weigh s x.1) = (∑' n, massAt L ν n * weigh s n) ^ h := by
  rw [freeSum, mean_map]
  simp only [weigh_sum]
  rw [Gauss.mean_each_prod (f := fun _ (x : ℤ × Bool) => weigh s x.1), prod_const, card_univ, Fintype.card_fin, ← mean_map _ Prod.fst (weigh s), mean]
  simp only [freeScore_fst]
/-- A tail of the uncut scores. -/
theorem uncut_tail (h1 : 1 ≤ h) (h7 : h ≤ 9) (t : ℤ) {y : ℝ} (hy : y ≤ t * unit - 1 / 10 ^ 11) : ∑' n, uncut L h n * ind (t ≤ n) ≤ (1 + 2⁻¹ ^ 200) ^ 20 * reach L h y := by
  have : Nonempty (Fin h) := ⟨⟨0, h1⟩⟩
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have h7' : (h : ℝ) ≤ 9 := by exact_mod_cast h7
  have V : r2 ≤ h * s2 := by nlinarith [r2_le, r2_pos]
  have e (n : ℤ) : uncut L h n = ∫⁻ θ, sumMass (fun i => dithered (θ i)) n ∂Measure.pi fun _ : Fin h => free L := by
    have m (k : Fin h → ℤ) : Measurable fun θ : Fin h → ℝ => ∏ i, dithered (θ i) (k i) := Finset.measurable_prod _ fun i _ => (measurable_dither _).comp (measurable_pi_apply i)
    simp only [uncut_eq, sumMass, massAt_chi]
    rw [lintegral_tsum fun k => by split_ifs; exacts [(m k).aemeasurable, aemeasurable_const]]
    refine tsum_congr fun k => ?_
    split_ifs
    exacts [(Pingo.Scores.Proof.lintegral_pi_prod (fun _ => free L) fun i => measurable_dither (k i)).symm, lintegral_zero.symm]
  have m (n : ℤ) : Measurable fun θ : Fin h → ℝ => sumMass (fun i => dithered (θ i)) n := Measurable.ennreal_tsum fun k => by
    split_ifs
    exacts [Finset.measurable_prod _ fun i _ => (measurable_dither _).comp (measurable_pi_apply i), measurable_const]
  simp only [e, ← lintegral_mul_const _ (m _)]
  rw [← lintegral_tsum fun n => ((m n).mul_const _).aemeasurable, reach, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (factor_eq ▸ ENNReal.ofReal_ne_top))]
  refine lintegral_mono fun θ => ?_
  have a (n : ℤ) : sumMass (fun i => dithered (θ i)) n ≤ (1 + 2⁻¹ ^ 200) ^ (2 * h) * Prem.onGrid (∑ i, (θ i - r2 / 2)) (h * s2) n := by
    have b := sumMass_le (c := fun _ => 1 + 2⁻¹ ^ 200) (fun i n => (dithered_within (θ i) n).1) n
    have c := (sumMass_onGrid (fun i => θ i - r2 / 2) (fun _ => s2) (fun _ => r2_le) n).1
    simp only [Fintype.card_fin, prod_const, sum_const, card_univ, nsmul_eq_mul] at b c
    rw [two_mul, pow_add, mul_assoc]
    exact b.trans (mul_le_mul_right c _)
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (a n) _).trans ?_
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (tail_onGrid _ V _) _).trans ?_
  rw [← mul_assoc, ← pow_add, sq_sqrt (r2_pos.le.trans V)]
  refine mul_le_mul' (pow_le_pow_right₀ le_self_add (by omega)) ?_
  rw [show ∑ i, (θ i - r2 / 2) = -(h * s2) / 2 + (∑ i, θ i + h * (unit ^ 2 / 24)) by simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, r2, s2]; ring,
    ← gaussianReal_map_add_const, Measure.map_apply (by fun_prop) measurableSet_Ici]
  refine measure_mono fun x hx => ?_
  obtain ⟨u1, u2⟩ := unit_near
  have u3 : h * (unit ^ 2 / 24) ≤ 9 * (unit / 24) := mul_le_mul h7' (by nlinarith) (by positivity) (by norm_num)
  simp only [Set.mem_preimage, Set.mem_Ici] at hx ⊢
  linarith

/-! ## Sums over the terms of the comb -/
theorem tsum_terms (I : Set ℤ) (μ G : ℤ → ℝ≥0∞) : ∑' v, terms L I μ v * G v =
    ∑' K : I, 2 ^ (-(K.1 + 1)) * mean L.tooth fun e => ∑' n, μ n * G (n + (K.1 * (3 * 2 ^ 37) + e)) := by
  simp only [terms, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun K => ?_
  simp only [mul_assoc, mean, ← ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun e => ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addRight (K.1 * (3 * 2 ^ 37) + e : ℤ)).tsum_eq]
  exact tsum_congr fun n => by rw [Equiv.coe_addRight, sub_sub, add_sub_cancel_right]
theorem mean_tooth (g : ℕ → ℝ≥0∞) : mean L.tooth g = (∑ J : Fin (teeth L).length, g ((teeth L).getD J 0)) / (teeth L).length := by
  rw [Line.tooth]
  by_cases c : L.comb = 64
  · rw [if_pos c, show teeth L = shortComb from if_pos c, mean_map, mean_bind']; simp only [mean_pure']; rw [mean_unif, Fintype.card_fin]; rfl
  · rw [if_neg c, show teeth L = combIntegers from if_neg c, mean_map, mean_bind']; simp only [mean_pure']; rw [mean_unif, Fintype.card_fin]; rfl
theorem teeth_facts (L : Line) : 0 < (teeth L).length ∧ ∀ J : Fin (teeth L).length, let x : ℚ := (teeth L).getD J 0 * 168111 / 10 ^ 17
    (teeth L).getD J 0 < 3 * 2 ^ 37 ∧ ((#{j : Fin (teeth L).length | (teeth L).getD J 0 ≤ (teeth L).getD j 0} : ℕ) + (teeth L).length) *
      (∑ m ∈ range 8, x ^ m / m.factorial + x ^ 8 * 9 / (40320 * 8)) ≤ 2.018 * (teeth L).length := by
  by_cases c : L.comb = 64
  · rw [show teeth L = shortComb from if_pos c]; decide +kernel
  · rw [show teeth L = combIntegers from if_neg c]; decide +kernel
theorem tooth_lt {e : ℕ} (he : e ∈ L.tooth.support) : (e : ℤ) < 3 * 2 ^ 37 := by
  by_contra c
  refine he ?_
  rw [← mean_ind_eq, mean_tooth, sum_eq_zero fun J _ => ind_neg fun q => c (by exact_mod_cast q ▸ ((teeth_facts L).2 J).1), ENNReal.zero_div]
theorem count_exp {y : ℤ} (y1 : y < 3 * 2 ^ 37) :
    ((#{j : Fin (teeth L).length | y ≤ (teeth L).getD j 0} : ℕ) + (teeth L).length) * exp (y * unit) ≤ 2.018 * (teeth L).length := by
  have f := (teeth_facts L).2
  generalize teeth L = l at *
  rcases ({j : Fin l.length | y ≤ l.getD j 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : exp (y * unit) ≤ 2 := by
      rw [← exp_log two_pos, log_two_eq]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast y1.le) unit_pos.le)
    rw [e, card_empty]; push_cast; nlinarith [(Nat.cast_nonneg l.length : (0 : ℝ) ≤ _)]
  obtain ⟨J, hJ, least⟩ := exists_min_image _ (fun j : Fin l.length => l.getD j 0) e
  have yJ := (mem_filter.1 hJ).2
  have sub : #{j : Fin l.length | y ≤ l.getD j 0} ≤ #{j : Fin l.length | l.getD J 0 ≤ l.getD j 0} := card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, least j hj⟩
  have c := (Rat.cast_le (K := ℝ)).2 (f J).2
  have m : (l.getD J 0 : ℝ) < 3 * 2 ^ 37 := by exact_mod_cast (f J).1
  have yJ : (y : ℝ) ≤ l.getD J 0 := by exact_mod_cast yJ
  push_cast at c
  generalize l.getD J 0 = k at c m yJ sub
  have b := Real.exp_bound' (x := k * 168111 / 10 ^ 17) (by positivity) (by linarith) (n := 8) (by norm_num)
  refine le_trans (mul_le_mul (by gcongr) ((exp_le_exp.2 ?_).trans (b.trans_eq ?_)) (exp_pos _).le (by positivity)) c
  · nlinarith [unit_near.2, unit_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · norm_num [Nat.factorial]
/-- The coin exceeds `x` nats with a chance of at most `1.009 e^{-x}`. -/
theorem comb_tail (I : Set ℤ) (t : ℤ) : ∑' K : I, 2 ^ (-(K.1 + 1)) * mean L.tooth (fun e => ind (t ≤ K.1 * (3 * 2 ^ 37) + e)) ≤ .ofReal (1.009 * exp (-(t * unit))) := by
  obtain ⟨k, y, y0, y1, rfl⟩ : ∃ k y : ℤ, 0 ≤ y ∧ y < 3 * 2 ^ 37 ∧ t = k * (3 * 2 ^ 37) + y := ⟨t / (3 * 2 ^ 37), t % (3 * 2 ^ 37), by omega, by omega, by omega⟩
  have N0 : (0 : ℝ) < (teeth L).length := Nat.cast_pos.2 (teeth_facts L).1
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun K : ℤ => 2 ^ (-(K + 1)) * mean L.tooth fun e =>
    ind (k * (3 * 2 ^ 37) + y ≤ K * (3 * 2 ^ 37) + e)).trans ((ENNReal.tsum_le_tsum (g := fun K =>
      (if K = k then (2 : ℝ≥0∞) ^ (-(k + 1)) * ((#{j : Fin (teeth L).length | y ≤ (teeth L).getD j 0} : ℕ) / (teeth L).length) else 0) +
        (Set.Ici (k + 1)).indicator (fun K => 2 ^ (-(K + 1))) K) fun K => ?_).trans ?_)
  · rcases lt_trichotomy K k with a | rfl | a
    · refine (mul_le_mul_right (mean_le _ fun e he => (ind_neg (by have := tooth_lt he; omega)).le) _).trans ?_
      simp
    · refine le_add_right (le_of_eq ?_)
      simp only [if_true, add_le_add_iff_left, mean_tooth, ind, sum_boole]
    · refine le_add_left ?_
      rw [Set.indicator_of_mem (Set.mem_Ici.2 (by omega))]
      exact mul_le_of_le_one_right' (mean_ind_le_one ..)
  · rw [ENNReal.tsum_add, tsum_ite_eq, ← _root_.tsum_subtype, tsum_halves, ← ofReal_two_zpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (teeth L).length,
      ← ENNReal.ofReal_div_of_pos N0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : exp (-(((k * (3 * 2 ^ 37) + y : ℤ) : ℝ) * unit)) = 2 ^ (-(k + 1)) * 2 / exp (y * unit) := by
      rw [← zpow_add_one₀ two_ne_zero, ← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, ← exp_sub, log_two_eq]
      congr 1; push_cast; ring
    have p : (0 : ℝ) < 2 ^ (-(k + 1)) := by positivity
    have c := (div_le_iff₀ N0).2 (count_exp (L := L) y1)
    rw [mul_div_right_comm, add_div, div_self N0.ne'] at c
    rw [e, ← mul_div_assoc 1.009, le_div_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left c p.le]

/-! ## The three parts of the lack -/
theorem low_part (h1 : 1 ≤ h) (h7 : h ≤ 9) (hi : ℤ) : ∑' v, terms L (Set.Iio 0) (uncut L h) v * ind (L.start - hi ≤ v) ≤ (1 + 2⁻¹ ^ 200) ^ 20 *
    ∑' K : Set.Iio (0 : ℤ), 2 ^ (-(K.1 + 1)) * mean L.tooth fun e => reach L h (L.level / 1000 - 1 / 10 ^ 10 - (K.1 * log 2 + e * unit) - hi * unit) := by
  rw [tsum_terms, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun K => ?_
  rw [mul_left_comm (_ ^ 20), ← mean_mul _ (_ ^ 20)]
  refine mul_le_mul_right (mean_mono _ fun e _ => ?_) _
  simp only [← sub_le_iff_le_add]
  refine uncut_tail h1 h7 _ ?_
  have s := (units_near (L.level / 1000)).1
  rw [log_two_eq, Row.start]; push_cast; linarith [unit_near.2]
theorem high_part (hL : L ∈ lines) (h7 : h ≤ 9) (lo : ℤ) {lam : ℝ} (l0 : 0 ≤ lam) (l1 : lam ≤ 100) :
    ∑' v, terms L (Set.Ici L.chain) (uncut L h) v * ind (v < L.start + Row.window - lo) ≤ (1 + 2⁻¹ ^ 200) ^ 20 * .ofReal (2⁻¹ ^ L.chain *
      exp (lam * (L.level / 1000 + 3.5 - L.chain * log 2 + 1 / 10 ^ 10 - lo * unit) + spread L h (-lam))) := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have m : ∑' n, uncut L h n * weigh (-lam) n ≤ (1 + 2⁻¹ ^ 200) ^ 20 * .ofReal (exp (spread L h (-lam))) := by
    have e : ∑' n, uncut L h n * weigh (-lam) n = mean ((freeSum L (chiLaw 257) h).map (·.1)) (weigh (-lam)) := by simp only [mean, uncut]
    rw [e, mean_map, mgf_freeSum]
    refine (pow_le_pow_left' (mgf_chi hL (by linarith)) h).trans ?_
    rw [mul_pow, ← pow_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    refine mul_le_mul' (pow_le_pow_right₀ le_self_add (by omega)) (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    have : 0 ≤ h * (lam * (unit ^ 2 / 24)) := by positivity
    rw [spread]; linarith
  rw [tsum_terms]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun K => 2 ^ (-(K.1 + 1)) *
    (.ofReal (exp (lam * (L.level / 1000 + 3.5 - L.chain * log 2 + 1 / 10 ^ 10 - lo * unit))) * ∑' n, uncut L h n * weigh (-lam) n))
    fun K => mul_le_mul_right (mean_le _ fun e _ => ?_) _) ?_
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => (mul_le_mul_right (ind_below L.toRow lo n l0 ?_) _).trans_eq (mul_left_comm ..)
    have := Set.mem_Ici.1 K.2
    omega
  · rw [ENNReal.tsum_mul_right, tsum_halves, ← ofReal_two_zpow, zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_mul (by positivity),
      exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm (_ ^ 20), mul_left_comm (_ ^ 20)]
    exact mul_le_mul_right (mul_le_mul_right m _) _
/-- One score with a radius beyond the ends. -/
theorem beyond_one (hL : L ∈ lines) : ∑' n, massAt L ((chiLaw 257).restrict (radii true)) n * weigh 1 n ≤ .ofReal (1.00001 * (2.32 * 2⁻¹ ^ 78)) := by
  obtain ⟨-, -, -, ⟨B1, B2⟩, ⟨t1, -⟩, ⟨c1, c2⟩, -⟩ := facts hL
  simp only [massAt]
  rw [tsum_lintegral _ (measurable_scoreAt L), ENNReal.ofReal_mul (by norm_num)]
  refine (lintegral_mono (g := fun p => .ofReal 1.00001 * .ofReal (exp (-(p.1 * L.B * p.2 0) - (L.t * p.1 ^ 2 / 2 - L.Ct)))) fun p => ?_).trans ?_
  · refine (mgf_dithered _ 1).trans (le_trans (le_of_eq ?_) ((factor_exp (s := 1) (by norm_num) _).trans_eq (ENNReal.ofReal_mul (by norm_num))))
    congr 3
    unfold scoreAt; ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), radii_true]
    refine mul_le_mul_right ((lintegral_mono (g := fun _ => .ofReal 1.16) fun r => (sphere_exp sphereMgf (r * L.B) (L.t * r ^ 2 / 2 - L.Ct)).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_) _
    · refine (exp_le_exp.2 (show _ ≤ (0.141 : ℝ) by nlinarith [sq_nonneg r, mul_le_mul B2 B2 (by linarith) (by norm_num)])).trans ?_
      have := Real.exp_bound' (x := 0.141) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith
    · rw [setLIntegral_const]
      refine (mul_le_mul_right ((measure_mono (t := Set.Iic (endAt 0) ∪ Set.Ici (endAt 63)) fun r hr => ?_).trans (measure_union_le ..)) _).trans ?_
      · exact (not_and_or.1 hr).imp (fun a => (not_le.1 a).le) not_lt.1
      · rw [chi_low, chi_high, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
theorem logMgf_one (hL : L ∈ lines) : logMgf L 1 = 0 := by rw [logMgf, Line.Ct]; ring_nf
theorem cut_part (hL : L ∈ lines) (h7 : h ≤ 9) (I : Set ℤ) (hi : ℤ) :
    ∑' v, terms L I (beyond L h) v * ind (L.start - hi ≤ v) ≤ .ofReal (2.35 * 2⁻¹ ^ 78 * h * exp (hi * unit - L.level / 1000)) := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have m : ∑' n, beyond L h n * weigh 1 n ≤ .ofReal (h * (1.0001 * (2.32 * 2⁻¹ ^ 78))) := by
    simp only [beyond]
    rw [← mean_ind_snd, freeSum, mean_map]
    refine (mean_mono _ (g' := fun n => ∑ i, ∏ j, (if j = i then ind ((n j).2 = true) else 1) * weigh 1 (n j).1) fun n _ => ?_).trans ?_
    · simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, ← sum_mul, weigh_sum, decide_eq_true_eq]
      refine mul_le_mul_left ?_ _
      simpa using ind_exists_mem_le univ fun i => (n i).2 = true
    rw [mean_sum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [Gauss.mean_each_prod (f := fun j (x : ℤ × Bool) => (if j = i then ind (x.2 = true) else 1) * weigh 1 x.1)]
    refine (prod_le_prod' (g := fun j => (if j = i then .ofReal (2.32 * 2⁻¹ ^ 78) else 1) * .ofReal 1.00001) fun j _ => ?_).trans ?_
    · split_ifs
      · rw [mean_ind_snd, mul_comm, ← ENNReal.ofReal_mul (by norm_num)]
        simpa only [freeScore_apply] using beyond_one hL
      · simp only [one_mul]
        rw [← mean_map _ Prod.fst (weigh 1), mean]
        simp only [freeScore_fst]
        simpa [logMgf_one hL] using (mgf_chi hL (s := 1) (by norm_num)).trans (factor_exp (by norm_num) _)
    · rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _), prod_const, card_univ, Fintype.card_fin, mul_comm,
        ← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (p := 1.0001) (by norm_num)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num) h7).trans (by norm_num))) _
  have e : ∑' v, terms L I (beyond L h) v * ind (L.start - hi ≤ v) =
      ∑' n, beyond L h n * ∑' K : I, 2 ^ (-(K.1 + 1)) * mean L.tooth fun e => ind (L.start - hi - n ≤ K.1 * (3 * 2 ^ 37) + e) := by
    simp only [tsum_terms, mean, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm (f := fun (n : ℤ) (K : I) => _)]
    refine tsum_congr fun K => ENNReal.tsum_comm.trans (tsum_congr fun n => tsum_congr fun e => ?_)
    rw [show ind (L.start - hi ≤ n + (K.1 * (3 * 2 ^ 37) + e)) = ind (L.start - hi - n ≤ K.1 * (3 * 2 ^ 37) + e) from ind_congr (by omega)]
    ring
  rw [e]
  refine (ENNReal.tsum_le_tsum (g := fun n => .ofReal (1.009 * exp ((hi - L.start) * unit)) * (beyond L h n * weigh 1 n)) fun n => ?_).trans ?_
  · refine (mul_le_mul_right (comb_tail I _) _).trans_eq ?_
    rw [mul_left_comm, weigh, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
    congr 4
    push_cast; ring
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right m _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : exp ((hi - L.start) * unit) ≤ exp (hi * unit - L.level / 1000) * 1.0001 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Real.exp_bound_div_one_sub_of_interval (x := 1 / 10 ^ 5) (by norm_num) (by norm_num)).trans (by norm_num)) (exp_pos _).le)
    rw [← exp_add, exp_le_exp, Row.start]
    linarith [(units_near (L.level / 1000)).1, unit_near.2]
  have p : (0 : ℝ) ≤ h * 2⁻¹ ^ 78 := by positivity
  have q := mul_nonneg p (exp_pos (hi * unit - L.level / 1000)).le
  nlinarith [mul_le_mul_of_nonneg_left a p]
theorem lackMass : LackMass := by
  intro L hL h hi lo lam h1 h7 l0 l1
  have k : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) ^ 20 ≤ .ofReal (1 + 2⁻¹ ^ 150) := by
    rw [factor_eq, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e (v : ℤ) : lack L h hi lo v = terms L (Set.Iio 0) (uncut L h) v * ind (L.start - hi ≤ v) + terms L (Set.Ico 0 L.chain) (beyond L h) v * ind (L.start - hi ≤ v) +
      terms L (Set.Ici L.chain) (uncut L h) v * ind (v < L.start + Row.window - lo) := by
    rw [← add_mul, mul_ind, mul_ind, lack]
  simp only [e, ENNReal.tsum_add]
  rw [mul_add (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  exact add_le_add (add_le_add ((low_part h1 h7 hi).trans (mul_le_mul_left k _))
    ((cut_part hL h7 _ hi).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))))) ((high_part hL h7 lo l0 l1).trans (mul_le_mul_left k _))

/-! ## A pass by a wrap -/
theorem mgf_shells (hL : L ∈ lines) (h7 : h ≤ 9) {s : ℝ} (s0 : -100 ≤ s) (hs : s ≤ 100) : mean (freeSum L shells h) (fun x => weigh s x.1) ≤ .ofReal (1.001 * exp (spread L h s)) := by
  have := shells_prob
  have := sphereLaw_prob (n := 257) (by norm_num)
  have a : (2 : ℝ) ^ (-67.9 : ℝ) ≤ 0.0001 := (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-67.9 : ℝ) ≤ -(14 : ℕ) by norm_num)).trans (by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
  have b (n : ℤ) : massAt L shells n ≤ .ofReal 1.0001 * massAt L (chiLaw 257) n := by
    have m := (measurable_dither n).comp (measurable_scoreAt L)
    rw [massAt, massAt, lintegral_prod (fun p => dithered (scoreAt L p) n) m.aemeasurable, lintegral_prod (fun p => dithered (scoreAt L p) n) m.aemeasurable, shells_eq, lintegral_add_measure,
      show (1.0001 : ℝ) = 1 + 0.0001 by norm_num, ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, add_mul, one_mul]
    refine add_le_add (lintegral_mono' inner_le le_rfl) ((lintegral_mono' extra_le le_rfl).trans ?_)
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal a) _
  have one : ∑' n, massAt L shells n * weigh s n ≤ .ofReal (1.0001 * (1.00001 * exp (logMgf L s + s2 * (s ^ 2 - s) / 2))) := by
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (b n) _).trans ?_
    simp only [mul_assoc (ENNReal.ofReal 1.0001)]
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := 1.0001) (by norm_num)]
    exact mul_le_mul_right ((mgf_chi hL s0).trans (factor_exp hs _)) _
  rw [mgf_freeSum]
  refine (pow_le_pow_left' one h).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← mul_assoc, mul_pow, ← exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul ((pow_le_pow_right₀ (by norm_num) h7).trans (by norm_num)) le_rfl (exp_pos _).le (by norm_num))
variable {R : Rotation} {C : Finset (Party L.toRow)} {e : Party L.toRow → Option Entry} {ω : Party L.toRow → Twist R} {c : Chal}
/-- The cheaters add an integer between their least and their largest total. -/
theorem passes_total {v : ℤ} {p : Party L.toRow → Score × ℤ} (h : Passes L C e ω c v p) : Provable L C e ω c ∧
    ∃ a, least L C e ω c ≤ a ∧ a ≤ most L C e ω c ∧ L.start ≤ (v + a) % 16476570255361 ∧ (v + a) % 16476570255361 < L.start + Row.window := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l hl => (h1 l hl).imp fun x hx => ⟨hx.1, hx.2.1⟩, ?_⟩
  have : ∀ l ∈ C, ∃ a : ℤ, sInf (scores L e ω c l) - L.slack ≤ a ∧ a ≤ sSup (scores L e ω c l) + L.slack ∧ (p l).1 = a := fun l hl => by
    obtain ⟨x, hx, -, r1, r2, s, hs, es⟩ := h1 l hl
    have f := (scores_facts (L := L) (ω := ω) (ch := c) (Option.mem_def.1 hx)).1
    have m : x.score L (ω l) c (p l).2 ∈ scores L e ω c l := ⟨x, hx, _, ⟨sub_nonneg.1 r1.1, sub_nonneg.1 r2.1⟩, rfl⟩
    have a := abs_le.1 hs
    exact ⟨_, by linarith [csInf_le f.bddBelow m, a.1], by linarith [le_csSup f.bddAbove m, a.2], es⟩
  choose! a ha using this
  have e : (v + ∑ l ∈ C, (p l).1 : Score) = ((v + ∑ l ∈ C, a l : ℤ) : Score) := by
    rw [Int.cast_add, Int.cast_sum, sum_congr rfl fun l hl => (ha l hl).2.2]
  rw [e, Row.InWindow, ZMod.val_intCast, prime_eq] at h2
  exact ⟨∑ l ∈ C, a l, sum_le_sum fun l hl => (ha l hl).1, sum_le_sum fun l hl => (ha l hl).2.1, h2⟩
theorem wrapMass : WrapMass := by
  intro R L hL C h e ω c s s' h7 s0 s1 s0' s1'
  by_cases P : Provable L C e ω c
  swap
  · rw [ind_neg P, zero_mul]
    exact mean_le _ fun v _ => (ind_neg fun a => P (passes_total a.1.choose_spec).1).le
  rw [ind_pos P, one_mul, total]
  simp only [mean_bind', mean_pure']
  refine (mean_mono _ (g' := fun n => .ofReal (exp (s * (most L C e ω c * unit - 11.4))) * weigh s n.1 +
    .ofReal (exp (s' * (-(least L C e ω c * unit) - 12))) * weigh (-s') n.1) fun n _ => ?_).trans ?_
  · rw [Line.coin]
    simp only [mean_bind', mean_pure']
    refine mean_le _ fun bits _ => mean_le _ fun J hJ => ind_le fun a => ?_
    obtain ⟨u1, u2⟩ := unit_near
    simp only [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    have far : 6782000000000 ≤ n.1 + most L C e ω c ∨ n.1 + least L C e ω c ≤ -7140000000000 := by
      obtain ⟨-, x, x1, x2, x3, x4⟩ := passes_total a.1.choose_spec
      have b := a.2
      have := tooth_lt hJ; have := window_mem; have := (facts hL).size.2.2.2.2.1
      have : 0 ≤ L.start ∧ L.start ≤ 3530000000000 := by rw [Check.start_eq hL]; exact (by decide +kernel : ∀ L ∈ lines, 0 ≤ L.follow.level ∧ L.follow.level ≤ 3530000000000) L hL
      simp only [Safe, P, true_and, decide_eq_true_eq] at b
      generalize ((List.ofFn bits).takeWhile id).length = K at *
      by_cases k : K < L.chain
      · simp only [if_pos k] at x3 x4 b
        omega
      · simp only [if_neg k, Row.far, prime_eq] at x3 x4
        omega
    rcases far with b | b
    · refine le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
      have b : (6782000000000 : ℝ) ≤ n.1 + most L C e ω c := by exact_mod_cast b
      rw [← mul_add]
      exact mul_nonneg s0 (by nlinarith)
    · refine le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
      have b : (n.1 + least L C e ω c : ℝ) ≤ -7140000000000 := by exact_mod_cast b
      rw [neg_mul s', ← mul_neg s', ← mul_add]
      exact mul_nonneg s0' (by nlinarith)
  · rw [mean_add, mean_mul, mean_mul, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((mul_le_mul_right (mgf_shells hL h7 (by linarith) s1) _).trans_eq ?_)
      ((mul_le_mul_right (mgf_shells hL h7 (s := -s') (by linarith) (by linarith)) _).trans_eq ?_) <;>
      rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_add, mul_left_comm]

end Glaze.Game.Joined.Qty
