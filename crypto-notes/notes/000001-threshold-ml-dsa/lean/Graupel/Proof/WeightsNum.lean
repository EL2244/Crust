import Graupel.Proof.RangeBase
import Graupel.Proof.RangeNum
import Graupel.Proof.WeightsSpec
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Weights
open Classical Function Common
open Graupel.Reshare.Range (chance vectors weights weight chance_eq rpow_lt_nat)
open scoped ENNReal
variable {α β : Type}

theorem each_unif (n : ℕ) [Fintype α] [Nonempty α] : (each n fun _ => unif α) = unif (Fin n → α) := by
  ext v
  simp [each_apply, ENNReal.inv_pow]
theorem each_push {n : ℕ} (p : Fin n → PMF α) (f : α → β) :
    (each n fun i => (p i).map f) = (each n p).map fun v i => f (v i) := by
  induction n with
  | zero => exact (congrArg PMF.pure (funext fun i => i.elim0)).trans (PMF.pure_map ..).symm
  | succ n ih =>
    show ((p 0).map f).bind (fun a => (each n fun i => (p i.succ).map f).bind fun v => .pure (Fin.cons a v : Fin _ → β)) =
      ((p 0).bind fun a => (each n fun i => p i.succ).bind fun v => .pure (Fin.cons a v : Fin _ → α)).map _
    simp only [ih, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem chance_map (p : PMF α) (f : α → β) (E : β → Prop) : chance (p.map f) E = chance p fun a => E (f a) := by
  rw [chance_eq, chance_eq, mean_map]
theorem eps_pos : 0 < eps := by unfold eps; positivity
theorem ofReal_eps : ENNReal.ofReal eps = 11 * 2 ^ (-233.5 : ℝ) := by
  rw [eps, ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  simp
theorem law_decode : (unif Drawn).map decode = vectors 15360 := by
  have one : weights 15360 = (unif (Fin 15360 → Fin 256)).map fun v k => ((v k).val : ℤ) - 128 := by
    rw [← each_unif]; exact each_push (fun _ => unif (Fin 256)) fun k => (k.val : ℤ) - 128
  rw [vectors, one, each_push, each_unif]; rfl
theorem decodes : Decodes := ⟨law_decode, fun E h => by rwa [← chance_map _ decode E, law_decode, ofReal_eps]⟩

theorem root_eps : √eps ≤ 0.99 / 2 ^ 115 := by
  have r : (2 : ℝ) ^ (-233.5 : ℝ) ≤ 1.415 / 2 ^ 234 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-233.5 : ℝ) * (2 : ℕ) = -(467 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  refine Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_left r (by norm_num)).trans (by norm_num)⟩
theorem root_mass : √(2 ^ 22 * mass) = 1 / 2 ^ 245 := by
  rw [mass, show (2 : ℝ) ^ 22 * (1 / 2 ^ 512) = (1 / 2 ^ 245) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
theorem figures : Figures := by
  have m : 0 < mass := by unfold mass; positivity
  have e := eps_pos
  refine ⟨?_, fun d q N hd hq hN => ?_, fun d q hd hq => ?_, fun d q hd hq => ?_, ?_⟩
  · rw [mass, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    have s : √(2 ^ 22 * (q + N) * mass) ≤ √(2 ^ 22 * q * mass) + √(2 ^ 22 * N * mass) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : 0 ≤ 2 * √(2 ^ 22 * q * mass) * √(2 ^ 22 * N * mass) := by positivity
      linarith
    rw [grows, floor, Real.sqrt_mul e.le, Real.sqrt_mul e.le]
    linarith
  · have t : 0 ≤ d * q := by positivity
    have s : √(2 ^ 22 * q * mass) ≤ 1 / 2 ^ 245 * √(d * q) := by
      rw [← root_mass, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ 2 ^ 22 * mass * ((d - 1) * q) := by have := sub_nonneg.2 hd; positivity
      linarith
    have g : grows d q ≤ 1 / 2 ^ 114 * √(d * q) := by
      rw [grows, Real.sqrt_mul e.le]
      have := mul_le_mul_of_nonneg_right root_eps (Real.sqrt_nonneg (d * q))
      have c : (2 * (0.99 / 2 ^ 115) + 2 * (1 / 2 ^ 245) : ℝ) ≤ 1 / 2 ^ 114 := by norm_num
      have := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (d * q))
      linarith
    have := pow_le_pow_left₀ (by unfold grows; positivity) g 2
    rw [mul_pow, Real.sq_sqrt t] at this
    calc _ ≤ 2 ^ 36 * ((1 / 2 ^ 114) ^ 2 * (d * q)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · have t : 0 < d * q := by positivity
    have g : (2 * √(eps * (d * q))) ^ 2 ≤ grows d q ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at g
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left g (by positivity))
    have k : (2 : ℝ) ^ (5.4 : ℝ) < 44 := by
      simpa using rpow_lt_nat 44 27 5 (e := 5.4) (by norm_num) (by norm_num) (by norm_num)
    have j : (2 : ℝ) ^ (36.1 : ℝ) * 2 ^ (-233.5 : ℝ) * 2 ^ (5.4 : ℝ) = 1 / 2 ^ 192 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, show (36.1 + -233.5 + 5.4 : ℝ) = -(192 : ℕ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have := mul_lt_mul_of_pos_left k (show 0 < (2 : ℝ) ^ (36.1 : ℝ) * 2 ^ (-233.5 : ℝ) * (d * q) by positivity)
    calc _ = (2 : ℝ) ^ (36.1 : ℝ) * 2 ^ (-233.5 : ℝ) * 2 ^ (5.4 : ℝ) * (d * q) := by rw [j]; ring
      _ < _ := by rw [eps]; linarith
  · have a : √(eps * 2 ^ 84) = √eps * 2 ^ 42 := by
      rw [Real.sqrt_mul e.le, show (2 : ℝ) ^ 84 = (2 ^ 42) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have b : √(2 ^ 22 * 2 ^ 84 * mass) = 1 / 2 ^ 203 := by
      rw [mass, show (2 : ℝ) ^ 22 * 2 ^ 84 * (1 / 2 ^ 512) = (1 / 2 ^ 203) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have g : floor (2 ^ 84) ≤ 1 / 2 ^ 73 := by
      rw [floor, a, b]
      have := mul_le_mul_of_nonneg_right root_eps (show (0 : ℝ) ≤ 2 ^ 42 by positivity)
      exact (add_le_add_left this _).trans (by norm_num)
    exact (pow_le_pow_left₀ (by unfold floor; positivity) g 2).trans (by norm_num)
end Graupel.Proof.Weights
