import Moulin.Proof.Engine.Tail
open _root_.Common Moulin.Base Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Moulin.Sampler (weights)

theorem gauss_tail {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    mean (gauss s 0) (fun z => if |(z : ℝ)| ≤ a then 0 else 1) ≤ 2 * .ofReal (exp (-(a ^ 2 / (2 * s ^ 2)))) := by
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss s 0) (fun z => if e * (z : ℝ) ≤ a then 0 else 1) ≤
      .ofReal (exp (-(a ^ 2 / (2 * s ^ 2)))) := by
    refine (Tail.markov _ (fun z : ℤ => e * (z : ℝ)) (t := a / s ^ 2) (by positivity) a).trans ?_
    simp only [← mul_assoc]
    refine (mul_le_mul_right (Tail.proxy_gauss hs (a / s ^ 2 * e)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, mul_pow, he]
    congr 2
    field_simp
    ring
  rw [two_mul]
  refine le_trans ?_ (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num)))
  rw [← Moulin.Base.mean_add]
  refine Moulin.Base.mean_mono _ fun z _ => ?_
  by_cases h : |(z : ℝ)| ≤ a
  · rw [if_pos h]; exact zero_le
  · rw [if_neg h]
    by_cases h1 : 1 * (z : ℝ) ≤ a
    · rw [if_neg (c := -1 * (z : ℝ) ≤ a) fun h2 => h (abs_le.2 ⟨by linarith, by linarith⟩)]; exact le_add_self
    · rw [if_neg h1]; exact le_self_add
theorem length_weights (i last : ℕ) : (weights i last).length ≤ i + 1 := by unfold weights; split_ifs <;> simp
theorem under_two {i last : ℕ} (hi : 1 ≤ i) (h60 : i ≤ 60) (hl : last ≤ w (i + 1)) :
    Hint.Under (.ofReal 2) ((Dist.wide i last).pmf false) ((Dist.wide i last).pmf true) :=
  (Dist.ratio_of_near rfl (Dist.near_wide hi hl)).mono <| by
    have h (e : ℝ) (he : 100 ≤ e) : 1 + (2 : ℝ) ^ (-e) ≤ exp (1 / 2 ^ 100) := by
      linarith [add_one_le_exp (1 / 2 ^ 100 : ℝ), Tail.two_rpow_le he]
    have h1 : (1 : ℝ) ≤ exp (1 / 2 ^ 100) := one_le_exp (by positivity)
    have := length_weights i last
    generalize (weights i last).length = n at *
    calc _ ≤ exp (1 / 2 ^ 100) ^ n * exp (1 / 2 ^ 100) ^ (n - 1) := by gcongr <;> exact h _ (by norm_num)
      _ ≤ exp (1 / 2 ^ 100) ^ 130 := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
      _ ≤ 2 := by
        rw [← exp_nat_mul]
        exact (exp_le_exp.2 (by norm_num; linarith [log_two_gt_d9])).trans_eq (exp_log two_pos)
theorem aim_sq (i last : ℕ) : (Dist.wide i last).aim.1 ^ 2 = 13.2 ^ 2 * (((weights i last).map (· ^ 2)).sum : ℕ) := by
  have h : ((weights i last).map fun k : ℕ => (k : ℝ) ^ 2).sum = (((weights i last).map (· ^ 2)).sum : ℕ) := by
    simp [Nat.cast_list_sum, Function.comp_def]
  rw [Dist.aim, spread, mul_pow, h, sq_sqrt (Nat.cast_nonneg _)]
theorem wide_tail {i last a : ℕ} (hi : 1 ≤ i) (h60 : i ≤ 60) (hl : last ≤ w (i + 1))
    (h0 : 0 < ((weights i last).map (· ^ 2)).sum)
    (ha : 1046 * ((weights i last).map (· ^ 2)).sum ≤ a ^ 2) :
    mean ((Dist.wide i last).pmf false) (fun n => if n.natAbs ≤ a then 0 else 1) ≤ 1 / 2 := by
  have hs2 := aim_sq i last
  have h0' : (0 : ℝ) < (((weights i last).map (· ^ 2)).sum : ℕ) := by exact_mod_cast h0
  have ha' : 1046 * ((((weights i last).map (· ^ 2)).sum : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast ha
  have hs : 0 < (Dist.wide i last).aim.1 := lt_of_le_of_ne (by rw [Dist.aim, spread]; positivity) fun h => by
    rw [← h] at hs2; nlinarith
  refine ((under_two hi h60 hl).mean _).trans ?_
  have := gauss_tail hs (Nat.cast_nonneg (α := ℝ) a)
  have e (n : ℤ) : |(n : ℝ)| ≤ a ↔ n.natAbs ≤ a := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
  simp only [e] at this
  refine (mul_le_mul_right this _).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_div_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : exp (-((a : ℝ) ^ 2 / (2 * (Dist.wide i last).aim.1 ^ 2))) ≤ exp (-3) := by
    rw [exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity), hs2]; nlinarith
  have h8 : exp (-3) ≤ 1 / 8 := by
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp (1 : ℝ)]) 3)
  linarith
end MoulinUnaided.Engine.Witness.Small
