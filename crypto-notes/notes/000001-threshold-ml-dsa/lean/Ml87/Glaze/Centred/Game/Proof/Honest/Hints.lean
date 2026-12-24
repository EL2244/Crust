import Ml87.Glaze.Centred.Game.Statement.Honest
import Ml87.Glaze.Common.Smoothing.Statement
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Centred.Game.Proof.Honest.Hints` at the constants of ML-DSA-87.
/-! # Glaze, the honest run: under each pick some response passes Combine -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly Common.Smoothing Classical JointTest Real
open Finset hiding image

theorem prod_density {n : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin n → ℝ) :
    ∏ i, density s (y i) = 2 ^ n * exp (-∑ i, 3 * y i ^ 2 / (8 * s ^ 2)) * ∏ i, density (2 * s) (y i) := by
  rw [← sum_neg_distrib, exp_sum, ← Fin.prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold density
  rw [mul_assoc, ← mul_div_assoc, ← exp_add, show -(3 * y i ^ 2 / (8 * s ^ 2)) + -y i ^ 2 / (2 * (2 * s) ^ 2) = -y i ^ 2 / (2 * s ^ 2) by
    field_simp; ring]
  field_simp
theorem long_sum {n b : ℕ} {s : ℝ} {y : Fin n → ℤ} (h : b < size y) (hs : 0 < s) (hb : 2700 * (8 * s ^ 2) ≤ 3 * b ^ 2) :
    2700 ≤ ∑ i, 3 * (y i : ℝ) ^ 2 / (8 * s ^ 2) := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt size_le_iff.2 h.not_ge)
  have a : (b : ℝ) ≤ |(y i : ℝ)| := by exact_mod_cast (show (b : ℤ) ≤ |y i| by rw [Int.abs_eq_natAbs]; omega)
  refine le_trans ?_ (single_le_sum (fun j _ => by positivity) (mem_univ i))
  rw [le_div_iff₀ (by positivity), ← sq_abs (y i : ℝ)]
  nlinarith [pow_le_pow_left₀ b.cast_nonneg a 2]
/-- Each vector is the image of a short pair. Else its coset would have at most half the mass that it has at twice the widths. -/
theorem exists_short {A : Mat} (e : Even (2⁻¹ ^ 110) (√32 * 941) 941 A) (t : Common.Vec 8 Fq) :
    ∃ y : Pair, size y.1 ≤ 500000 ∧ size y.2 ≤ 100000 ∧ image A y = t := by
  by_contra! long
  have r : √32 ≤ 5.66 := sqrt_le_iff.2 (by norm_num)
  have a := abs_le.1 (e (fun _ => 5800, fun _ => 1000) 0 (fun _ => by linarith) (fun _ => by norm_num) t)
  have b := abs_le.1 (e (fun _ => 2 * 5800, fun _ => 2 * 1000) 0 (fun _ => by linarith) (fun _ => by norm_num) t)
  simp only [cosetMass, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero] at a b
  have pos {n : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin n → ℝ) : 0 ≤ ∏ i, density s (y i) := prod_nonneg fun _ _ => by unfold density; positivity
  have half (y : Pair) : (if image A y = t then (∏ i, density 5800 (y.1 i)) * ∏ i, density 1000 (y.2 i) else 0) ≤
      2⁻¹ * if image A y = t then (∏ i, density (2 * 5800) (y.1 i)) * ∏ i, density (2 * 1000) (y.2 i) else 0 := by
    split_ifs with c
    swap; · simp
    rw [prod_density (s := 5800) (by norm_num), prod_density (s := 1000) (by norm_num), mul_mul_mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pos (by norm_num) _) (pos (by norm_num) _))
    have big : 2700 ≤ ∑ i, 3 * (y.1 i : ℝ) ^ 2 / (8 * 5800 ^ 2) + ∑ i, 3 * (y.2 i : ℝ) ^ 2 / (8 * 1000 ^ 2) := by
      have z {n} (y : Fin n → ℤ) (s : ℝ) : 0 ≤ ∑ i, 3 * (y i : ℝ) ^ 2 / (8 * s ^ 2) := sum_nonneg fun _ _ => by positivity
      by_cases h : size y.1 ≤ 500000
      · exact le_add_of_nonneg_of_le (z ..) (long_sum (not_le.1 fun h' => long y h h' c) (by norm_num) (by norm_num))
      · exact le_add_of_le_of_nonneg (long_sum (not_le.1 h) (by norm_num) (by norm_num)) (z ..)
    rw [← exp_log two_pos, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_neg]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [log_two_lt_d9]
  have s : Summable fun y : Pair => if image A y = t then (∏ i, density (2 * 5800) (y.1 i)) * ∏ i, density (2 * 1000) (y.2 i) else 0 := by
    by_contra n
    rw [tsum_eq_zero_of_not_summable n] at b
    norm_num at b
  have le := (Summable.of_nonneg_of_le (fun y => by split_ifs; exacts [mul_nonneg (pos (by norm_num) _) (pos (by norm_num) _), le_rfl])
    half (s.mul_left _)).tsum_le_tsum half (s.mul_left _)
  rw [tsum_mul_left] at le
  replace le := mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ q ^ 2048 by positivity)
  have : (2⁻¹ : ℝ) ^ 110 ≤ 0.1 := by norm_num
  rw [mul_left_comm] at le
  linarith [a.1, b.2]
/-- Some sum of responses gives a signature with no hint. -/
theorem exists_hints (k : Public) (e : Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) (p : Pick) : ∃ v, (combine k 0 p (modq v)).isSome := by
  obtain ⟨y, y1, y2, hy⟩ := exists_short e ((fun i => 523776 * ((p.high i).val : Fq)) + scale p.c (scaleUp (high k.2)))
  have z : modq p.offset + modq (y.1 - p.offset) - scale p.c (modq (0 : Pair).1) = modq y.1 := by
    rw [Prod.fst_zero, modq_zero, scale_zero, sub_zero, modq_sub, add_sub_cancel]
  have mid : ∀ w : ZMod 16, decompose (523776 * (w.val : Fq)) = ((w.val : ℤ), 0) := by decide +kernel
  have r (i) : useHint false ((k.1.2.app (modq y.1) - scale p.c (scaleUp (high k.2))) i) = p.high i := by
    have a := congrFun hy i
    have b := high_stable (523776 * ((p.high i).val : Fq)) (-y.2 i) (by have := size_le_iff.1 y2 i; rw [mid]; omega)
    simp only [image, modq, Pi.add_apply] at a
    refine (congrArg _ ?_).trans (b.trans (by rw [useHint_form, mid]; simp))
    simp only [Pi.sub_apply, Int.cast_neg]
    exact (sub_eq_iff_eq_add.2 (by linear_combination a))
  refine ⟨y.1 - p.offset, ?_⟩
  simp only [combine, z, highBits_form, r, ne_eq, not_true_eq_false, decide_false, implies_true, true_and]
  rw [if_pos ⟨(size_centred_modq _).trans_lt (by omega), by simp [Common.weight]⟩]
  rfl

end Glaze.Game
