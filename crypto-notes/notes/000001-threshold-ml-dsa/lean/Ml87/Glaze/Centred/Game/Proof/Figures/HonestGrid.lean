import Ml87.Glaze.Centred.Game.Proof.Figures.Plan
import Ml87.Glaze.Centred.Game.Proof.Premises.Tilt
import Ml87.Glaze.Centred.Game.Proof.Premises.Grid
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `Glaze.Centred.Game.Proof.Figures.HonestGrid` at the constants of ML-DSA-87.
/-! # Moments and tails of the honest scores on the grid -/
noncomputable section
namespace Glaze.Game.Qty.Honest
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Prem Prem.Grid
open Finset hiding image
open scoped ENNReal

/-- The weight `e^{s x}` of a score `x` of `n` units. -/
def weigh (s : ℝ) (n : ℤ) : ℝ≥0∞ := .ofReal (exp (s * (n * unit)))

theorem weigh_sum {ι : Type} (s : ℝ) (t : Finset ι) (n : ι → ℤ) : weigh s (∑ i ∈ t, n i) = ∏ i ∈ t, weigh s (n i) := by
  simp only [weigh]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum, ← sum_mul, Int.cast_sum]

theorem onGrid_weigh (m s : ℝ) {V : ℝ} (hV : 0 < V) (n : ℤ) :
    onGrid m V n * weigh s n = .ofReal (exp (s * m + s ^ 2 * V / 2)) * onGrid (m + s * V) V n := by
  have hu := unit_mem.1
  unfold onGrid weigh
  rw [← ENNReal.ofReal_mul (mul_nonneg hu.le (gaussianPDFReal_nonneg ..)), ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hV.le]
  rw [mul_assoc, mul_assoc, ← exp_add, mul_left_comm (exp _), mul_left_comm (exp _), ← exp_add]
  congr 3
  field_simp; ring

/-- The moment generating function of normal masses on the grid. -/
theorem mgf_onGrid (m s : ℝ) {V : ℝ} (hV : r2 ≤ V) :
    ∑' n, onGrid m V n * weigh s n ≤ (1 + 2⁻¹ ^ 200) * .ofReal (exp (s * m + s ^ 2 * V / 2)) := by
  simp only [onGrid_weigh m s (r2_pos.trans_le hV)]
  rw [ENNReal.tsum_mul_left, mul_comm]
  exact mul_le_mul_left ((tsum_onGrid _ (nine_le (by linarith [r2_pos]))).1.trans_eq (mul_one _)) _

theorem mgf_of_le {f : ℤ → ℝ≥0∞} {m V : ℝ} (hV : r2 ≤ V) (h : ∀ n, f n ≤ (1 + 2⁻¹ ^ 200) * onGrid m V n) (s : ℝ) :
    ∑' n, f n * weigh s n ≤ (1 + 2⁻¹ ^ 200) ^ 2 * .ofReal (exp (s * m + s ^ 2 * V / 2)) := by
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (h n) _).trans ?_
  simp only [mul_assoc, sq (1 + 2⁻¹ ^ 200 : ℝ≥0∞)]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (mgf_onGrid m s hV) _

theorem freeMass_chi_le (B : ℝ) (n : ℤ) :
    freeMass B (chiLaw 257) n ≤ (1 + 2⁻¹ ^ 200) * onGrid (-(B ^ 2 + r2) / 2) (B ^ 2 + s2) n := by
  have := (lintegral_dithered_within 0 (-B ^ 2 / 2) (sq_nonneg B) n).1
  simp only [zero_add] at this
  rw [freeMass_chi, add_comm (B ^ 2) s2, show -(B ^ 2 + r2) / 2 = -B ^ 2 / 2 - r2 / 2 by ring]
  exact this

/-- One score with an uncut radius. -/
theorem mgf_chi (B s : ℝ) : ∑' n, freeMass B (chiLaw 257) n * weigh s n ≤
    (1 + 2⁻¹ ^ 200) ^ 2 * .ofReal (exp ((B ^ 2 + s2) * (s ^ 2 - s) / 2 + s * (unit ^ 2 / 24))) := by
  refine (mgf_of_le (by linarith [r2_le, sq_nonneg B]) (freeMass_chi_le B) s).trans_eq ?_
  congr 3
  unfold r2 s2; ring

variable (ρ : Row)
theorem mean_freeScore (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : ℤ → ℝ≥0∞) :
    mean (freeScore ρ ν) (fun x => g x.1) = ∑' n, freeMass ρ.B ν n * g n := by
  rw [← mean_map _ Prod.fst g, mean]
  exact tsum_congr fun n => by rw [← freeScore_fst]
theorem mgf_freeSum (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℕ) (s : ℝ) :
    mean (freeSum ρ ν h) (fun x => weigh s x.1) = (∑' n, freeMass ρ.B ν n * weigh s n) ^ h := by
  rw [freeSum, mean_map]
  simp only [weigh_sum]
  rw [Gauss.mean_each_prod (f := fun _ (x : ℤ × Bool) => weigh s x.1)]
  simp only [mean_freeScore, prod_const, card_univ, Fintype.card_fin]

/-- The sum of the uncut scores has normal masses. -/
theorem uncut_le {h : ℕ} (h1 : 1 ≤ h) (n : ℤ) :
    uncut ρ h n ≤ (1 + 2⁻¹ ^ 200) ^ (2 * h) * onGrid (-spread ρ h / 2 + h * (unit ^ 2 / 24)) (spread ρ h) n := by
  have : Nonempty (Fin h) := ⟨⟨0, h1⟩⟩
  have a := uncut_eq (ι := Fin h) ρ
  have b := sumMass_le (ι := Fin h) (c := fun _ => 1 + 2⁻¹ ^ 200) (fun _ => freeMass_chi_le ρ.B) n
  have c := (sumMass_onGrid (ι := Fin h) (fun _ => -(ρ.B ^ 2 + r2) / 2) (fun _ => ρ.B ^ 2 + s2)
    (fun _ => by linarith [r2_le, sq_nonneg ρ.B]) n).1
  simp only [Fintype.card_fin, prod_const, sum_const, card_univ, nsmul_eq_mul] at a b c
  rw [a, two_mul, pow_add, mul_assoc]
  refine b.trans (mul_le_mul_right (c.trans_eq ?_) _)
  congr 2
  unfold spread r2 s2; ring

/-! ## Tails -/
theorem tsum_ceil (g : ℤ → ℝ≥0∞) : ∑' n, .ofReal unit * g n = ∫⁻ x, g ⌈x / unit⌉ := by
  have hu := unit_mem.1
  have m : Measurable fun x : ℝ => ⌈x / unit⌉ := (measurable_id.div_const _).ceil
  rw [← lintegral_map measurable_from_top m, lintegral_countable']
  refine tsum_congr fun n => ?_
  have : (fun x : ℝ => ⌈x / unit⌉) ⁻¹' {n} = Set.Ioc ((n - 1) * unit) (n * unit) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.ceil_eq_iff, Set.mem_Ioc, lt_div_iff₀ hu, div_le_iff₀ hu]
  rw [Measure.map_apply m (measurableSet_singleton n), mul_comm, this, Real.volume_Ioc]
  congr 2; ring

theorem pdf_anti (m : ℝ) (v : NNReal) {x y : ℝ} (h : (x - m) ^ 2 ≤ (y - m) ^ 2) : gaussianPDF m v y ≤ gaussianPDF m v x := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

theorem half_le (m : ℝ) (v : NNReal) {a : ℝ} (h : a ≤ m) : 1 ≤ 2 * gaussianReal m v (Set.Ici a) := by
  have e : gaussianReal m v (Set.Iic m) = gaussianReal m v (Set.Ici m) := by
    have := gaussianReal_map_const_sub (μ := m) (v := v) (2 * m)
    rw [show 2 * m - m = m by ring] at this
    conv_lhs => rw [← this, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro _ <;> linarith
  calc 1 = gaussianReal m v (Set.Iic m ∪ Set.Ici m) := by rw [Set.Iic_union_Ici, measure_univ]
    _ ≤ _ := (measure_union_le ..).trans (by rw [e, two_mul]; gcongr)

/-- A tail of normal masses on the grid is at most the tail of the normal distribution from one unit earlier. -/
theorem tail_onGrid (m : ℝ) {V : ℝ} (hV : r2 ≤ V) (t : ℤ) :
    ∑' n, onGrid m V n * ind (t ≤ n) ≤ (1 + 2⁻¹ ^ 200) ^ 2 * gaussianReal m V.toNNReal (Set.Ici ((t - 1) * unit)) := by
  have hu := unit_mem.1
  have v0 : V.toNNReal ≠ 0 := by simpa using r2_pos.trans_le hV
  have e (E : ℤ → Prop) : ∑' n, onGrid m V n * ind (E n) = ∫⁻ x, gaussianPDF m V.toNNReal (⌈x / unit⌉ * unit) * ind (E ⌈x / unit⌉) := by
    rw [← tsum_ceil fun n => gaussianPDF m V.toNNReal (n * unit) * ind (E n)]
    exact tsum_congr fun n => by rw [onGrid, ENNReal.ofReal_mul hu.le, mul_assoc]; rfl
  have up (x : ℝ) : x ≤ ⌈x / unit⌉ * unit := (div_le_iff₀ hu).1 (Int.le_ceil _)
  have iff (x : ℝ) : t ≤ ⌈x / unit⌉ ↔ (t - 1) * unit < x := by rw [Int.le_ceil_iff, lt_div_iff₀ hu]
  rcases le_total m ((t - 1) * unit) with c | c
  · refine le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ le_self_add))
    rw [e, gaussianReal_apply _ v0, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun x => ?_
    by_cases a : t ≤ ⌈x / unit⌉
    · have b := (iff x).1 a
      rw [ind_pos a, mul_one, Set.indicator_of_mem (Set.mem_Ici.2 b.le)]
      exact pdf_anti _ _ (pow_le_pow_left₀ (by linarith) (by linarith [up x]) 2)
    · rw [ind_neg a, mul_zero]; exact zero_le
  · have low : gaussianReal m V.toNNReal (Set.Iio ((t - 1) * unit)) ≤ ∑' n, onGrid m V n * ind ¬ t ≤ n := by
      rw [e fun n => ¬ t ≤ n, gaussianReal_apply _ v0, ← lintegral_indicator measurableSet_Iio]
      refine lintegral_mono fun x => ?_
      by_cases b : x < (t - 1) * unit
      · have a : ¬ t ≤ ⌈x / unit⌉ := fun a => b.not_gt ((iff x).1 a)
        have d : (⌈x / unit⌉ : ℝ) ≤ t - 1 := by exact_mod_cast (by omega : ⌈x / unit⌉ ≤ t - 1)
        have d' := mul_le_mul_of_nonneg_right d hu.le
        rw [ind_pos a, mul_one, Set.indicator_of_mem (Set.mem_Iio.2 b)]
        refine pdf_anti _ _ ?_
        rw [sub_sq', sub_sq']
        nlinarith [up x]
      · rw [Set.indicator_of_notMem (s := Set.Iio _) b]; exact zero_le
    have all : ∑' n, onGrid m V n * ind (t ≤ n) + ∑' n, onGrid m V n * ind ¬ t ≤ n ≤ 1 + 2⁻¹ ^ 200 := by
      simp only [← ENNReal.tsum_add, ← mul_add, ind_add_ind_not, mul_one]
      exact (tsum_onGrid _ (nine_le (by linarith [r2_pos]))).1.trans_eq (mul_one _)
    have one := prob_add_prob_compl (μ := gaussianReal m V.toNNReal) (measurableSet_Ici (a := (t - 1) * unit))
    rw [Set.compl_Ici] at one
    have hf := half_le m V.toNNReal c
    have fin := measure_ne_top (gaussianReal m V.toNNReal) (Set.Iio ((t - 1) * unit))
    generalize gaussianReal m V.toNNReal (Set.Ici _) = p at *
    generalize gaussianReal m V.toNNReal (Set.Iio _) = q at *
    generalize (2⁻¹ : ℝ≥0∞) ^ 200 = ε at *
    have : ∑' n, onGrid m V n * ind (t ≤ n) ≤ p + ε := (ENNReal.add_le_add_iff_right fin).1
      (((add_le_add le_rfl low).trans all).trans_eq (by rw [← one]; ring))
    calc _ ≤ p + ε * (2 * p) := this.trans (add_le_add le_rfl (le_mul_of_one_le_right' hf))
      _ ≤ p + ε * (2 * p) + ε ^ 2 * p := le_self_add
      _ = _ := by ring

/-! ## Sums over the terms of the comb -/
theorem tsum_terms (I : Set ℤ) (μ G : ℤ → ℝ≥0∞) : ∑' v, terms I μ v * G v =
    ∑' K : I, ∑ J : Fin 128, 2 ^ (-(K.1 + 1)) / 128 * ∑' n, μ n * G (n + (K.1 * (3 * 2 ^ 37) + combIntegers.getD J 0)) := by
  simp only [terms, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun K => ?_
  simp only [sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun J _ => ?_
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addRight (K.1 * (3 * 2 ^ 37) + combIntegers.getD J 0 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Equiv.coe_addRight, mul_assoc, sub_sub, add_sub_cancel_right]
theorem tsum_terms' (I : Set ℤ) (μ G : ℤ → ℝ≥0∞) : ∑' v, terms I μ v * G v =
    ∑' n, μ n * ∑' K : I, ∑ J : Fin 128, 2 ^ (-(K.1 + 1)) / 128 * G (n + (K.1 * (3 * 2 ^ 37) + combIntegers.getD J 0)) := by
  simp only [tsum_terms, ← ENNReal.tsum_mul_left, mul_sum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun K => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact sum_congr rfl fun J _ => tsum_congr fun n => mul_left_comm ..
theorem ofReal_two_zpow (K : ℤ) : ENNReal.ofReal (2 ^ K) = 2 ^ K := by
  rw [← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.rpow_intCast, ENNReal.ofReal_ofNat]
theorem tsum_halves (a : ℤ) : ∑' K : Set.Ici a, (2 : ℝ≥0∞) ^ (-(K.1 + 1)) = 2 ^ (-a) := by
  let e : ℕ ≃ Set.Ici a := ⟨fun j => ⟨a + j, by simp⟩, fun K => (K.1 - a).toNat, fun j => by simp,
    fun K => Subtype.ext (by have := Set.mem_Ici.1 K.2; simp only; omega)⟩
  have (j : ℕ) : (2 : ℝ≥0∞) ^ (-((e j).1 + 1)) = 2 ^ (-a) * 2⁻¹ * 2⁻¹ ^ j := by
    rw [mul_assoc, ← pow_succ', ← ENNReal.inv_pow, ← zpow_natCast, ← ENNReal.zpow_neg, ← ENNReal.zpow_add (by simp) (by simp)]
    congr 1
    simp only [e, Equiv.coe_fn_mk]; push_cast; ring
  rw [← e.tsum_eq, funext this, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-! ## Rows and units -/
theorem log_two_eq : log 2 = 3 * 2 ^ 37 * unit := by unfold unit; field_simp
theorem unit_near : 1.6811 / 10 ^ 12 ≤ unit ∧ unit ≤ 1.68111 / 10 ^ 12 := by
  have a := log_two_gt_d9; have b := log_two_lt_d9
  rw [log_two_eq] at a b
  constructor <;> linarith
theorem units_near (x : ℝ) : x - unit / 2 ≤ units x * unit ∧ units x * unit ≤ x + unit / 2 := by
  have hu := unit_mem.1
  have := abs_le.1 (abs_sub_round (x / unit))
  have e : x = x / unit * unit := (div_mul_cancel₀ x hu.ne').symm
  unfold units
  constructor <;> nlinarith [this.1, this.2]
theorem comb_mem (J : Fin 128) : (0 : ℤ) ≤ combIntegers.getD J 0 ∧ (combIntegers.getD J 0 : ℤ) < 3 * 2 ^ 37 := by
  revert J; decide +kernel

end Glaze.Game.Qty.Honest
