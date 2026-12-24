import Common.Tools.Rounding
import Graupel.Proof.Delivery.NarrowNoise
import Graupel.Proof.Figures.Even
import Graupel.Statement.Delivery.Attempt
open Shared
/-! # Graupel: the challenge times s2 - t0

For a challenge with 49 signs, each coefficient of c s2 - c t0 is a sum of 49 signed integers of size at most 4,100. On the
uniform challenge of weight 49 the signs are independent, so the coefficient has the exponential moments of a normal value
of variance 49 * 4100 ^ 2, or less. SampleInBall on a uniform value gives each challenge of weight 49 with nearly the
uniform chance. -/
noncomputable section
namespace Graupel.Luck.Tail
open Classical Finset Real Common
open Common (mean ind mean_map mean_mono mean_mul mean_const mean_sum)
open Common (low_short scale_sub)
open Shared.Mldsa.Sib3 (ball mem_ball card_ball sum_ball_exp ball_nonempty)
open scoped ENNReal
attribute [local irreducible] Mldsa.Sib3.ball sampleInBall

/-! ## The form in the challenge -/
/-- The integer vector s2 - t0. -/
def rest (s : Pair) (t : Vec 6 Fq) : Vec 6 ℤ := s.2 - centred (t - fun k => ((high t k).val * 2 ^ 13 : Fq))
theorem rest_le {s : Pair} (hs : s ∈ testedKey.support) (t : Vec 6 Fq) (i) : |rest s t i| ≤ 4100 := by
  have m : s ∈ keyDistribution.support := by
    simp only [testedKey, testedKey, given] at hs
    split at hs
    exacts [((PMF.mem_support_filter_iff _).1 hs).2, hs]
  have a := abs_le.1 ((Proof.Sign.mem_stockKey.1 m).2 i)
  have b := low_short t i
  simp only [rest, centred, Pi.sub_apply]
  rw [abs_le]; omega
/-- The coefficient of c m in coefficient i of the product c v. -/
def factor (v : Vec 6 ℤ) (i : Fin (6 * 256)) (m : Fin 256) : ℤ :=
  (if i.modNat - m ≤ i.modNat then 1 else -1) * v (finProdFinEquiv (i.divNat, i.modNat - m))
theorem scale_eq (c : Challenge) (v : Vec 6 ℤ) (i) : scale c v i = ∑ m, c m * factor v i m := by
  rw [scale, ringMul, ← (Equiv.subLeft i.modNat).sum_comp]
  refine sum_congr rfl fun m _ => ?_
  simp only [factor, Equiv.subLeft_apply, sub_sub_cancel, Int.cast_id]
  split_ifs <;> ring
theorem factor_le {v : Vec 6 ℤ} {B : ℤ} (h : ∀ i, |v i| ≤ B) (i m) : |factor v i m| ≤ B := by
  rw [factor, abs_mul]
  split_ifs <;> simpa using h _
theorem sum_abs {c : Challenge} (hc : c ∈ ball 49) : ∑ m, |c m| = 49 := by
  obtain ⟨h, w⟩ := mem_ball.1 hc
  rw [Mldsa.Sib3.weight] at w
  rw [show (49 : ℤ) = (49 : ℕ) from rfl, ← w, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun m _ => by rcases h m with e | e | e <;> simp [e]
/-- For a challenge of weight 49, the centred value is the product over the integers. -/
theorem centred_eq {c : Challenge} (hc : c ∈ ball 49) {s : Pair} (hs : s ∈ testedKey.support) (t : Vec 6 Fq) (i) :
    centred (scale c (modq s.2) - scale c (t - fun k => ((high t k).val * 2 ^ 13 : Fq))) i =
      ∑ m, c m * factor (rest s t) i m := by
  have e : modq s.2 - (t - fun k => ((high t k).val * 2 ^ 13 : Fq)) = modq (rest s t) := by
    funext k; simp [modq, rest, centred]
  have cast : scale c (modq (rest s t)) i = (scale c (rest s t) i : ℤ) := by
    simp only [scale, ringMul, modq, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id]
  have small : |∑ m, c m * factor (rest s t) i m| ≤ 49 * 4100 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_abs hc, sum_mul]
    exact sum_le_sum fun m _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (factor_le (rest_le hs t) i m) (abs_nonneg _)
  rw [← scale_sub, e, centred, cast, scale_eq]
  have := abs_le.1 small
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [q]; push_cast; omega, by simp only [q]; push_cast; omega⟩

/-! ## Moments on the ball -/
theorem ball_pos : (0 : ℝ) < #(ball 49) := by exact_mod_cast (ball_nonempty (w := 49) (by norm_num)).card_pos
theorem ball_mgf (a : Fin 256 → ℤ) {B : ℝ} (h : ∀ m, |(a m : ℝ)| ≤ B) (l : ℝ) :
    ∑ c ∈ ball 49, exp (l * (∑ m, c m * a m : ℤ)) ≤ #(ball 49) * exp (l ^ 2 * (49 * B ^ 2) / 2) := by
  have e (c : Challenge) : l * (∑ m, c m * a m : ℤ) = ∑ m, (c m : ℝ) * (l * a m) := by
    push_cast; rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
  simp only [e]
  rw [sum_ball_exp, card_ball, Nat.cast_mul, mul_comm (Nat.choose 256 49 : ℝ), mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (exp (l ^ 2 * (49 * B ^ 2) / 2)) fun S hS => ?_).trans_eq ?_) (by positivity)
  · calc ∏ m ∈ S, cosh (l * a m) ≤ ∏ _m ∈ S, exp (l ^ 2 * B ^ 2 / 2) :=
          prod_le_prod₀ (fun _ _ => (cosh_pos _).le) fun m _ => (cosh_le_exp_half_sq _).trans <| exp_le_exp.2 <| by
            rw [mul_pow]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (h m)).1 (abs_le.1 (h m)).2)
              (sq_nonneg _)) (by norm_num)
      _ = exp (l ^ 2 * (49 * B ^ 2) / 2) := by
          rw [prod_const, (mem_powersetCard.1 hS).2, ← exp_nat_mul]; congr 1; push_cast; ring
  · rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The first good challenge -/
theorem good_mem {c : Challenge} (h : GoodChallenge c) : c ∈ ball 49 := by
  obtain ⟨⟨o, rfl⟩, -, -, -, w⟩ := h
  exact mem_ball.2 ⟨sampleInBall_trit o, w⟩
/-- SampleInBall on a uniform value gives each challenge of weight 49 with nearly the uniform chance. -/
theorem mean_ball (g : Challenge → ℝ≥0∞) : mean ((unif Out).map sampleInBall) (fun c => ind (c ∈ ball 49) * g c) ≤
    .ofReal (1.001 / #(ball 49)) * ∑ c ∈ ball 49, g c := by
  have one {c : Challenge} (hc : c ∈ ball 49) : (unif Out).map sampleInBall c ≤ .ofReal (1.001 / #(ball 49)) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact (Proof.Figures.share hc).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) ball_pos.le))
  rw [mean, tsum_eq_sum (s := ball 49) fun c hc => by simp [ind, hc], mul_sum]
  exact sum_le_sum fun c hc => by simp only [ind, hc, if_true, one_mul]; exact mul_le_mul' (one hc) le_rfl
/-- The first good challenge is one of 16 values of SampleInBall, and it has weight 49. -/
theorem mean_draw (g : Challenge → ℝ≥0∞) : mean challengeDraw (fun o => o.elim 0 fun jc => g jc.2) ≤
    16 * (.ofReal (1.001 / #(ball 49)) * ∑ c ∈ ball 49, g c) := by
  rw [challengeDraw, mean_map]
  calc _ ≤ mean (each 16 fun _ => (unif Out).map sampleInBall) fun c => ∑ j, ind (c j ∈ ball 49) * g (c j) := by
        refine mean_mono _ fun c _ => ?_
        cases e : firstGood c with
        | none => exact zero_le
        | some j =>
          have good : GoodChallenge (c j) := by simpa using List.find?_some e
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => ind (c j ∈ ball 49) * g (c j))
            (fun _ _ => zero_le) (mem_univ j))
          simp [ind, good_mem good]
    _ = ∑ j : Fin 16, mean ((unif Out).map sampleInBall) fun c => ind (c ∈ ball 49) * g c := by
        rw [mean_sum]; exact sum_congr rfl fun j _ => mean_at _ j fun c => ind (c ∈ ball 49) * g c
    _ ≤ _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_le_mul' le_rfl (mean_ball g)
end Graupel.Luck.Tail
