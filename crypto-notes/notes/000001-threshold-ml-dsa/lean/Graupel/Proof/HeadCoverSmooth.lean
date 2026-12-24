import Graupel.Proof.HeadCoverUnit
import Graupel.Proof.HeadCoverWrap
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

theorem exp_pair {r : ℝ} (h : |r| ≤ 0.2246) : 2 + 99 / 100 * r ^ 2 ≤ exp r + exp (-r) := by
  have a := (abs_le.1 (Real.exp_bound (x := r) (n := 4) (h.trans (by norm_num)) (by norm_num))).1
  have b := (abs_le.1 (Real.exp_bound (x := -r) (n := 4) (by rw [abs_neg]; exact h.trans (by norm_num)) (by norm_num))).1
  rw [(show Even 4 by decide).pow_abs] at a b
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a b
  have z : r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  push_cast at a b
  nlinarith [mul_le_mul_of_nonneg_right z (sq_nonneg r)]
theorem exp_small {r : ℝ} (h : |r| ≤ 0.2246) : exp r ≤ 128 / 100 ∧ |r * (exp r - 1)| ≤ 123 / 100 * r ^ 2 := by
  have a := abs_exp_sub_one_sub_id_le (x := r) (h.trans (by norm_num))
  have z : r ^ 2 ≤ 0.0505 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  refine ⟨by linarith [(abs_le.1 a).2, (abs_le.1 h).2], ?_⟩
  rw [show r * (exp r - 1) = r ^ 2 + r * (exp r - 1 - r) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  nlinarith [mul_le_mul h a (abs_nonneg _) (by norm_num), sq_nonneg r]
theorem shift_near (hC : Curve) {x r : ℝ} (hx : x ∈ Set.Icc (-0.69 : ℝ) 5.65) (hy : x - r ∈ Set.Icc (-0.69 : ℝ) 5.65)
    (h : |r| ≤ 0.2246) : |exp r * rising (x - r) - (plain x * exp r - slope x * r)| ≤ 2 / 10 ^ 18 + 42 / 10 ^ 12 * r ^ 2 := by
  obtain ⟨-, s, -, t⟩ := hC x hx
  obtain ⟨e1, e2⟩ := exp_small h
  have a := mul_le_mul e1 (hC _ hy).2.2.1 (abs_nonneg _) (by norm_num)
  have b := mul_le_mul e1 (t _ hy) (abs_nonneg _) (by norm_num)
  have c := mul_le_mul s e2 (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos (exp_pos r), ← abs_mul] at a b
  rw [← abs_mul] at c
  obtain ⟨a1, a2⟩ := abs_le.1 a; obtain ⟨b1, b2⟩ := abs_le.1 b; obtain ⟨c1, c2⟩ := abs_le.1 c
  exact abs_le.2 ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

variable (hT : Tails)
include hT
theorem size_le (φ : UnitDraws 219) : -14169865407 ≤ smooth φ ∧ smooth φ ≤ 14169865407 := abs_le.1 (hT.1 φ)
theorem ratio_le (φ : UnitDraws 219) : |smooth φ / natScale| ≤ 0.2246 := by
  have : |(smooth φ : ℝ)| ≤ 14169865407 := by exact_mod_cast hT.1 φ
  rw [abs_div, abs_of_pos nat_pos, div_le_iff₀ nat_pos]; linarith [nat_lo]
theorem mean_ratio : uniformMean (fun φ => smooth φ / natScale) = 0 := by
  have a := hT.2.1 fun z => z / natScale
  have b := mean_mul (-1) fun φ => smooth φ / natScale
  simp only [Int.cast_neg, neg_div, neg_one_mul] at a b
  linarith
theorem lift_near : 1 ≤ lift ∧ uniformMean (fun φ => (smooth φ / natScale) ^ 2) ≤ 312 / 10 ^ 7 := by
  have a := hT.2.1 fun z => exp (z / natScale)
  have b := mean_mono fun φ => exp_pair (ratio_le hT φ)
  have c : 0 ≤ uniformMean fun φ => (smooth φ / natScale) ^ 2 := (mean_const 0).symm.le.trans (mean_mono fun _ => sq_nonneg _)
  have i0 : 0 < 1 / natScale := one_div_pos.2 nat_pos
  have i1 : 1 / natScale ≤ 1 / 63101000000 := one_div_le_one_div_of_le (by norm_num) nat_lo
  have d := hT.2.2 (1 / natScale) (by rw [abs_of_pos i0]; linarith)
  have s : 614 * 10 ^ 14 * (1 / natScale) ^ 2 ≤ 15421 / 10 ^ 9 := by nlinarith
  have e := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 15421 / 10 ^ 9) (by norm_num [abs_of_pos]))).2
  have f := exp_le_exp.2 s
  simp only [Int.cast_neg, neg_div, one_div_mul_eq_div] at a d
  rw [mean_add, mean_add, mean_mul, mean_const, a] at b
  rw [lift]; exact ⟨by linarith, by linarith⟩
theorem chernoff (y c : ℝ) (hy : |y| = 239 / 10 ^ 10) : uniformMean (fun φ => exp (y * smooth φ + c)) ≤ exp (3508 / 100 + c) := by
  simp only [add_comm _ c, exp_add]
  rw [mean_mul]
  refine mul_le_mul_of_nonneg_left ((hT.2.2 y (by rw [hy]; norm_num)).trans (exp_le_exp.2 ?_)) (exp_pos _).le
  rw [← sq_abs, hy]; norm_num

theorem blur_near (hC : Curve) (a : ℤ) (h1 : -28700000000 ≤ a) (h2 : a ≤ 342300000000) :
    blur model a ≤ base * exp (-(a / natScale)) * (plain (a / natScale) * lift + 14 / 10 ^ 16) ∧ base * exp (-(a / natScale)) *
      (plain (a / natScale) * lift - 14 / 10 ^ 16 - 13 / 10 * exp (3508 / 100 + -(239 / 10 ^ 10 * a))) ≤ blur model a := by
  have g1 : (-28700000000 : ℝ) ≤ a := by exact_mod_cast h1
  have g2 : (a : ℝ) ≤ 342300000000 := by exact_mod_cast h2
  have K := mul_pos base_pos (exp_pos (-(a / natScale)))
  have low := (chernoff hT (-(239 / 10 ^ 10)) (239 / 10 ^ 10 * (a - 349707832321)) (by norm_num [abs_of_pos])).trans
    (exp_le_pow 70 (by push_cast; linarith))
  have high := chernoff hT (239 / 10 ^ 10) (-(239 / 10 ^ 10 * a)) (by norm_num [abs_of_pos])
  have sq := (lift_near hT).2
  have pt (φ : UnitDraws 219) := shift_near hC (inside (b := a) (by linarith) (by linarith)) (r := smooth φ / natScale)
    (by
      have := size_le hT φ
      rw [← sub_div, ← Int.cast_sub]
      exact inside (by exact_mod_cast by omega) (by exact_mod_cast by omega)) (ratio_le hT φ)
  have ex (φ : UnitDraws 219) : base * exp (-((a - smooth φ : ℤ) / natScale)) = base * exp (-(a / natScale)) * exp (smooth φ / natScale) := by
    rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
  have ar (φ : UnitDraws 219) : ((a - smooth φ : ℤ) : ℝ) / natScale = a / natScale - smooth φ / natScale := by push_cast; ring
  constructor
  · refine (mean_mono (g := fun φ => base * exp (-(a / natScale)) * (plain (a / natScale) * exp (smooth φ / natScale) +
      (-slope (a / natScale) * (smooth φ / natScale) + (2 / 10 ^ 18 + (42 / 10 ^ 12 * (smooth φ / natScale) ^ 2 +
      1024 * exp (-(239 / 10 ^ 10) * smooth φ + 239 / 10 ^ 10 * (a - 349707832321))))))) fun φ => ?_).trans ?_
    · have := size_le hT φ
      refine (model_le hC (by omega) (by omega) (exp_pos (-(239 / 10 ^ 10) * smooth φ + 239 / 10 ^ 10 *
        (a - 349707832321))).le fun h => one_le_exp ?_).trans ?_
      · have : (349707832321 : ℝ) ≤ a - smooth φ := by exact_mod_cast h
        linarith
      · rw [ex, ar, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ K.le
        nlinarith [(abs_le.1 (pt φ)).2, mul_le_mul_of_nonneg_right (exp_small (ratio_le hT φ)).1
          (exp_pos (-(239 / 10 ^ 10) * smooth φ + 239 / 10 ^ 10 * (a - 349707832321))).le]
    · simp only [mean_mul, mean_add, mean_const, mean_ratio hT]
      exact mul_le_mul_of_nonneg_left (by rw [lift]; linarith) K.le
  · refine le_trans ?_ (mean_mono (f := fun φ => base * exp (-(a / natScale)) * (plain (a / natScale) * exp (smooth φ / natScale) +
      (-slope (a / natScale) * (smooth φ / natScale) + (-(2 / 10 ^ 18) + (-(42 / 10 ^ 12) * (smooth φ / natScale) ^ 2 +
      -(13 / 10) * (exp (239 / 10 ^ 10 * smooth φ + -(239 / 10 ^ 10 * a)) +
        exp (-(239 / 10 ^ 10) * smooth φ + 239 / 10 ^ 10 * (a - 349707832321)))))))) fun φ => ?_)
    · simp only [mean_mul, mean_add, mean_const, mean_ratio hT]
      exact mul_le_mul_of_nonneg_left (by rw [lift]; linarith) K.le
    · have := size_le hT φ
      have p1 := exp_pos (239 / 10 ^ 10 * smooth φ + -(239 / 10 ^ 10 * a))
      have p2 := exp_pos (-(239 / 10 ^ 10) * smooth φ + 239 / 10 ^ 10 * (a - 349707832321))
      refine le_trans ?_ (le_model hC (by omega) (by omega) (add_pos p1 p2).le ?_)
      · rw [ex, ar, mul_assoc _ (exp (smooth φ / natScale))]
        refine mul_le_mul_of_nonneg_left ?_ K.le
        nlinarith [(abs_le.1 (pt φ)).1, mul_le_mul_of_nonneg_right (exp_small (ratio_le hT φ)).1 (add_pos p1 p2).le]
      · rintro (h | h)
        · have : (a : ℝ) - smooth φ ≤ 0 := by exact_mod_cast h
          exact (one_le_exp (by linarith)).trans (le_add_of_nonneg_right p2.le)
        · have : (349707832321 : ℝ) ≤ a - smooth φ := by exact_mod_cast h
          exact (one_le_exp (by linarith)).trans (le_add_of_nonneg_left p1.le)
end Graupel.Proof.Head.Cov

namespace Graupel.Proof.Head
open Real Graupel.Proof.Head.Cov
theorem smooth_of : Tails → Curve → Smooth := by
  intro hT hC a h2 e
  have K := mul_pos base_pos (exp_pos (-(a / natScale)))
  have L := mul_le_mul_of_nonneg_left (lift_near hT).1 K.le
  have he : e = base * exp (-(a / natScale)) * lift := by simp only [e]; ring
  rw [he]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, l⟩ := blur_near hT hC a (by omega) h2
    have : (2940000000 : ℝ) ≤ a := by exact_mod_cast h
    have t := mul_le_mul_of_nonneg_left
      (exp_le_pow 35 (s := 3508 / 100 + -(239 / 10 ^ 10 * a)) (by push_cast; linarith)) K.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, l⟩ := blur_near hT hC a (by omega) h2
    have : (2771423214 : ℝ) ≤ a := by exact_mod_cast h
    have t := mul_le_mul_of_nonneg_left
      (exp_le_pow 31 (s := 3508 / 100 + -(239 / 10 ^ 10 * a)) (by push_cast; linarith)) K.le
    linarith
  · linarith [(blur_near hT hC a h h2).1]
end Graupel.Proof.Head
