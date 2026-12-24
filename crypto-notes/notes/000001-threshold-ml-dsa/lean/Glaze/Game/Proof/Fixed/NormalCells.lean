import Glaze.Game.Proof.Fixed.Plan
import Glaze.Game.Proof.Fixed.NormalTail
/-! # A word is the cell of a normal value

The tail chance at the absolute value of a normal value is uniform on an interval, and its first bits give the word. -/
noncomputable section
namespace Glaze.Game.Fixed
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-- The upper tail. -/
def upper (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ici z)

instance : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

theorem real_Iic (z : ℝ) : (gaussianReal 0 1).real (Iic z) = 1 - upper z := by
  rw [upper, measureReal_congr Iio_ae_eq_Iic.symm, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]

theorem upper_sub {a b : ℝ} (h : a ≤ b) : upper a - upper b = (∫ x in a..b, exp (-x ^ 2 / 2)) / √(2 * π) := by
  rw [upper, upper, ← Ico_union_Ici_eq_Ici h, measureReal_union (disjoint_left.2 fun _ a b => a.2.not_ge b)
    measurableSet_Ici, add_sub_cancel_right,
    measureReal_congr Ico_ae_eq_Icc, normal_Icc h]

theorem upper_anti : StrictAnti upper := fun a b h => by
  have := div_pos (intervalIntegral.intervalIntegral_pos_of_pos (f := fun x => exp (-x ^ 2 / 2))
    integrable_bell.intervalIntegrable (fun _ => exp_pos _) h) (show 0 < √(2 * π) by positivity)
  linarith [upper_sub h.le]

theorem upper_pos (z : ℝ) : 0 < upper z := measureReal_nonneg.trans_lt (upper_anti (lt_add_one z))

theorem upper_zero : upper 0 = 1 / 2 := by
  have a := normal_neg (Ici 0)
  rw [neg_Ici, neg_zero, real_Iic] at a
  rw [upper] at *; linarith

theorem exists_upper {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : ∃ q, 0 ≤ q ∧ upper q = t := by
  have r : 0 < 1 / t := by positivity
  have c : ContinuousOn upper (Icc 0 (1 / t)) :=
    ((continuous_const (y := upper 0)).sub ((intervalIntegral.continuous_primitive (fun _ _ => integrable_bell.intervalIntegrable) 0).div_const
      √(2 * π))).continuousOn.congr fun z hz => by rw [Pi.sub_apply, ← upper_sub hz.1, sub_sub_cancel]
  have l : upper (1 / t) ≤ t := (mills r).trans (by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ r, mul_right_comm, mul_one_div_cancel h0.ne']
    linarith [root_two_pi.1, exp_le_one_iff.2 (show -(1 / t) ^ 2 / 2 ≤ 0 by linarith [sq_nonneg (1 / t)])])
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc' r.le c ⟨l, upper_zero ▸ h1⟩
  exact ⟨q, hq.1, e⟩

theorem below_eq_Ici (q : ℝ) : {z | upper z ≤ upper q} = Ici q := Set.ext fun _ => upper_anti.le_iff_ge

theorem real_below {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : (gaussianReal 0 1).real {z | upper z ≤ t} = t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [eq_empty_of_forall_notMem (s := {z | upper z ≤ 0}) fun z hz => (upper_pos z).not_ge hz, measureReal_empty]
  · obtain ⟨q, -, rfl⟩ := exists_upper h0 h1
    rw [below_eq_Ici, upper]

/-- The index of the cell of a value that is not negative. -/
def index (z : ℝ) : ℕ := ⌈2 ^ 192 * upper z⌉₊ - 1

theorem index_eq (z : ℝ) (j : ℕ) : index z = j ↔ (j : ℝ) / 2 ^ 192 < upper z ∧ upper z ≤ (j + 1 : ℕ) / 2 ^ 192 := by
  have p : 0 < ⌈2 ^ 192 * upper z⌉₊ := Nat.ceil_pos.2 (mul_pos (by positivity) (upper_pos z))
  rw [index, show ⌈2 ^ 192 * upper z⌉₊ - 1 = j ↔ ⌈2 ^ 192 * upper z⌉₊ = j + 1 by omega, Nat.ceil_eq_iff j.succ_ne_zero,
    div_lt_iff₀' (by positivity), le_div_iff₀' (by positivity), Nat.succ_sub_one]

theorem half_ge {j : ℕ} (h : j < 2 ^ 191) : ((j + 1 : ℕ) : ℝ) / 2 ^ 192 ≤ 1 / 2 := by
  have : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ 191 := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity), pow_succ]; linarith

theorem index_lt {z : ℝ} (h : 0 ≤ z) : index z < 2 ^ 191 := by
  have a := ((index_eq z _).1 rfl).1.trans_le ((upper_anti.antitone h).trans_eq upper_zero)
  rw [div_lt_iff₀ (by positivity), pow_succ] at a
  exact_mod_cast (show (index z : ℝ) < 2 ^ 191 by linarith)

theorem index_nonneg {z : ℝ} (h : index z < 2 ^ 191) : 0 ≤ z :=
  upper_anti.le_iff_ge.1 (upper_zero ▸ ((index_eq z _).1 rfl).2.trans (half_ge h))

theorem measurable_upper : Measurable upper := upper_anti.antitone.measurable

theorem cell_eq (j : ℕ) : {z | index z = j} = {z | upper z ≤ (j + 1 : ℕ) / 2 ^ 192} \ {z | upper z ≤ j / 2 ^ 192} := by
  ext z; simp only [mem_sdiff, mem_ofPred_eq, index_eq, not_le, and_comm]

theorem measurableSet_cell (j : ℕ) : MeasurableSet {z | index z = j} :=
  cell_eq j ▸ (measurableSet_le measurable_upper measurable_const).diff (measurableSet_le measurable_upper measurable_const)

theorem real_cell {j : ℕ} (h : j < 2 ^ 191) : (gaussianReal 0 1).real {z | index z = j} = 2⁻¹ ^ 192 := by
  have s : (j : ℝ) / 2 ^ 192 ≤ (j + 1 : ℕ) / 2 ^ 192 := by gcongr; omega
  have sub : {z | upper z ≤ j / 2 ^ 192} ⊆ {z | upper z ≤ (j + 1 : ℕ) / 2 ^ 192} := fun z hz => le_trans hz s
  rw [cell_eq, measureReal_sdiff sub (measurableSet_le measurable_upper measurable_const),
    real_below (by positivity) (half_ge h), real_below (by positivity) (s.trans (half_ge h)), ← sub_div, inv_pow]
  push_cast
  rw [add_sub_cancel_left, one_div]

/-- The word of a real number. -/
def wordOf (z : ℝ) : Word 192 := ⟨(if z < 0 then 2 ^ 191 else 0) + index |z|, by
  have := index_lt (abs_nonneg z)
  split_ifs <;> omega⟩

theorem wordOf_mod (z : ℝ) : (wordOf z).val % 2 ^ 191 = index |z| ∧ ((wordOf z).val < 2 ^ 191 ↔ 0 ≤ z) := by
  have := index_lt (abs_nonneg z)
  rw [← not_lt (a := z)]
  simp only [wordOf]
  split_ifs with h <;> simp only [h, not_true, not_false_iff, iff_true, iff_false] <;> omega

theorem fibre (x : Word 192) : wordOf ⁻¹' {x} =
    if x.val < 2 ^ 191 then {z | index z = x.val % 2 ^ 191} else -{z | index z = x.val % 2 ^ 191} \ {0} := by
  have l : x.val % 2 ^ 191 < 2 ^ 191 := Nat.mod_lt _ (by positivity)
  have t := x.isLt
  ext z
  obtain ⟨a, b⟩ := wordOf_mod z
  have u := (wordOf z).isLt
  rw [mem_preimage, mem_singleton_iff, Fin.ext_iff]
  split_ifs with h
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [mem_ofPred_eq, ← e, a, abs_of_nonneg (b.1 (e ▸ h))]
    · have z0 := index_nonneg ((show index z = _ from e) ▸ l)
      have := b.2 z0
      rw [abs_of_nonneg z0, show index z = _ from e] at a
      omega
  · refine ⟨fun e => ?_, fun ⟨e, n⟩ => ?_⟩
    · have z0 : z < 0 := not_le.1 fun c => h (e ▸ b.2 c)
      exact ⟨show index (-z) = _ by rw [← e, a, abs_of_neg z0], z0.ne⟩
    · have z0 : z < 0 := lt_of_le_of_ne (neg_nonneg.1 (index_nonneg ((show index (-z) = _ from e) ▸ l))) n
      have := mt b.1 z0.not_ge
      rw [abs_of_neg z0, show index (-z) = _ from e] at a
      omega

theorem bell_eq (a : ℝ) : exp (-a) = 2⁻¹ ^ 92 * exp (92 * log 2 - a) := by
  rw [sub_eq_add_neg, exp_add, show (92 : ℝ) = (92 : ℕ) from rfl, exp_nat_mul, exp_log two_pos, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

theorem upper_high : upper 11.3 ≤ 2⁻¹ ^ 96 := by
  refine (mills (by norm_num)).trans ?_
  have : exp (92 * log 2 - 11.3 ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by linarith [log_two_lt_d9])
  rw [neg_div, bell_eq, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  linarith [root_two_pi.1]

theorem upper_low : 2⁻¹ ^ 96 < upper 11.2 := by
  refine lt_of_lt_of_le ?_ ((le_normal_cell 11.3 (h := 0.1) (by norm_num)).trans (measureReal_mono fun z hz => ?_))
  · have := add_one_le_exp (92 * log 2 - 63.85)
    rw [show (-11.3 ^ 2 / 2 - 0.1 ^ 2 / 2 : ℝ) = -63.85 by norm_num, bell_eq, lt_div_iff₀ (by positivity)]
    linarith [root_two_pi.2, log_two_gt_d9]
  · exact le_trans (by norm_num) hz.1

theorem kept_iff (z : ℝ) : (wordOf z).Kept ↔ 2⁻¹ ^ 96 < upper |z| := by
  have p : 0 < ⌈2 ^ 192 * upper |z|⌉₊ := Nat.ceil_pos.2 (mul_pos (by positivity) (upper_pos _))
  rw [Word.Kept, (wordOf_mod z).1, index, show ∀ n : ℕ, 2 ^ 96 ≤ n - 1 ↔ 2 ^ 96 < n from fun n => by omega, Nat.lt_ceil,
    ← div_lt_iff₀' (by positivity)]
  norm_num

theorem normalCells : NormalCells := by
  refine ⟨wordOf, measurable_to_countable' fun x => ?_, fun x => ?_, fun z => ⟨fun k => ?_, fun h => ?_⟩⟩
  · rw [fibre]
    split_ifs
    exacts [measurableSet_cell _, (measurableSet_cell _).neg.diff (measurableSet_singleton _)]
  · have e := real_cell (j := x.val % 2 ^ 191) (Nat.mod_lt _ (by positivity))
    have : (gaussianReal 0 1).real (wordOf ⁻¹' {x}) = 2⁻¹ ^ 192 := by
      rw [fibre]
      split_ifs
      exacts [e, by rw [measureReal_congr (sdiff_null_ae_eq_self (measure_singleton _)), normal_neg, e]]
    rw [← ofReal_measureReal, this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · have top : |z| ≤ 11.3 := (upper_anti.lt_iff_gt.1 (upper_high.trans_lt ((kept_iff z).1 k))).le
    refine ⟨?_, top⟩
    obtain ⟨a, b⟩ := (index_eq |z| _).1 rfl
    obtain ⟨q, q0, e⟩ := exists_upper (t := (index |z| + 1 : ℕ) / 2 ^ 192) (by positivity) (half_ge (index_lt (abs_nonneg z)))
    have le : q ≤ |z| := upper_anti.le_iff_ge.1 (e ▸ b)
    have at' : normalAt (wordOf z) = (if 0 ≤ z then 1 else -1) * q := by
      simp only [normalAt, (wordOf_mod z).1, (wordOf_mod z).2, real_Iic, sub_le_sub_iff_left, ← e, below_eq_Ici, csInf_Ici]
    have m := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => exp (-63.845)) (g := fun x => exp (-x ^ 2 / 2)) le
      intervalIntegrable_const integrable_bell.intervalIntegrable fun x hx => exp_le_exp.2 (by nlinarith [hx.1, hx.2])
    have s := upper_sub le
    have w : upper q - upper |z| ≤ 2⁻¹ ^ 192 := by
      rw [e, inv_pow, Nat.cast_succ, add_div, one_div]; linarith
    rw [eq_div_iff (by positivity)] at s
    rw [intervalIntegral.integral_const, smul_eq_mul, bell_eq, ← s] at m
    have c : 0.9 ≤ exp (92 * log 2 - 63.845) := by linarith [add_one_le_exp (92 * log 2 - 63.845), log_two_gt_d9]
    have d := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (by positivity)) (sub_nonneg.2 le)).trans
      (m.trans (mul_le_mul w root_two_pi.2 (by positivity) (by positivity)))
    have f : |z| - q ≤ 2⁻¹ ^ 98 := by linarith
    rw [at']
    split_ifs with h
    · rw [abs_of_nonneg h] at f le
      rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]; exact f
    · rw [abs_of_neg (not_le.1 h)] at f le
      rw [abs_of_nonneg (by linarith)]; linarith
  · exact (kept_iff z).2 (upper_low.trans_le (upper_anti.antitone h))

end Glaze.Game.Fixed
