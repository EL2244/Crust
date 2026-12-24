import Ogive.Proof.Integers.PadOrder
import Ogive.Proof.Integers.Triangle
import Common.Tools.GaussShift
/-! # The count on independent lanes -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Common.Gauss Real
open scoped ENNReal
namespace Score
variable {β : Type} {p p' p'' : PMF β} {a l ε : ℝ}

theorem exp_rpow (x y : ℝ) : ENNReal.ofReal (exp x) ^ y = .ofReal (exp (x * y)) := by rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), exp_mul]
theorem exp_mul_exp (x y : ℝ) : ENNReal.ofReal (exp x) * .ofReal (exp y) = .ofReal (exp (x + y)) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_add]
theorem exp_mono {x y : ℝ} (h : x ≤ y) : ENNReal.ofReal (exp x) ≤ .ofReal (exp y) := ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)

/-- A bound on the ratio of masses after a step of finite order. -/
theorem ratio_after (ha : 1 < a) (h : renyi a p p' ≤ .ofReal (exp l)) (r : RatioLe (.ofReal (1 + ε)) p' p'') :
    renyi a p p'' ≤ .ofReal (exp (ε * (a - 1) + l)) := by
  rw [← exp_mul_exp]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have e := ENNReal.rpow_le_rpow ((r.mono (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp ε] : 1 + ε ≤ exp ε))) x) (by linarith : 0 ≤ a - 1)
  have k0 : ENNReal.ofReal (exp (ε * (a - 1))) ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), exp_rpow, ← ENNReal.inv_le_inv, ENNReal.mul_inv (.inl k0) (.inl ENNReal.ofReal_ne_top)] at e
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (mul_le_mul_right e _)) _
  rw [← mul_assoc, ENNReal.mul_inv_cancel k0 ENNReal.ofReal_ne_top, one_mul]

/-- A bound on the ratio of masses before a step of finite order. -/
theorem ratio_before (ha : 1 < a) (r : RatioLe (.ofReal (exp ε)) p p') (h : renyi a p' p'' ≤ .ofReal (exp l)) :
    renyi a p p'' ≤ .ofReal (exp (ε * a + l)) := by
  rw [← exp_mul_exp]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_div_assoc, ← exp_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (r x) (by linarith)) _

/-- A pad value costs four values. -/
theorem pad_order (ha : 1 < a) (h : renyi a (lane padTable) (gauss √(2 ^ 31)) ≤ .ofReal (exp l)) :
    renyi a (padOf (lane padTable)) (gauss ς) ≤ .ofReal (exp (1 / 2 ^ 100 * (a - 1) + 4 * l)) := by
  refine ratio_after ha ((renyi_map ha ..).trans ((renyi_each_pow ha 4 fun _ => h).trans_eq ?_)) padJoin
  rw [← ENNReal.rpow_natCast, exp_rpow, mul_comm]; rfl

/-- The first pad value, against a Gaussian whose centre lies within 10. -/
theorem first_pad (t : ℤ) (c : ℝ) (h : |t - c| ≤ 10) :
    renyi (2 ^ 14) ((padOf (lane padTable)).map (t - ·)) (gauss ς c) ≤ .ofReal (exp ((2 ^ 14 - 1) * (8.05 * unit + 1 / 2 ^ 94))) := by
  have s0 := ς_pos
  have e : (gauss ς).map (t - ·) = gauss ς t := by
    have := gauss_map_add s0.ne' (-0) t
    rw [← gauss_map_neg s0.ne', PMF.map_comp, neg_zero, zero_add] at this
    exact (congrArg (PMF.map · _) (funext fun x => by simp only [comp_apply]; ring)).trans this
  have one := (renyi_map (by norm_num) _ _ (t - ·)).trans (pad_order (a := 2 ^ 15) (by norm_num) padOrder)
  have two : renyi (2 ^ 15 - 1) (gauss ς t) (gauss ς c) ≤ .ofReal (exp (1 / 2 ^ 110 * (2 ^ 15 - 1) + (2 ^ 15 - 1) * (2 ^ 15 - 2) * 50 / 2 ^ 115)) := by
    refine (renyi_gauss_le (α := 2) (by norm_num) (abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le).2 (by norm_num) _ _).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have d0 := delta_nonneg 2
    have d1 := delta_lt_one (a := 2) (by norm_num)
    rw [exp_add, exp_mul]
    refine mul_le_mul (rpow_le_rpow (div_nonneg (by linarith) (by linarith)) (band_two.trans (by linarith [add_one_le_exp (1 / 2 ^ 110 : ℝ)])) (by norm_num))
      (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
    have : (t - c) ^ 2 ≤ 100 := by nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
    rw [ς_sq, div_le_iff₀ (by norm_num)]
    nlinarith
  refine (triangle _ _ (gauss ς t) _ _ (by norm_num)).trans ?_
  rw [show (2 * 2 ^ 14 : ℝ) = 2 ^ 15 by norm_num]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (e ▸ one) (by norm_num)) (ENNReal.rpow_le_rpow two (by norm_num))).trans ?_
  rw [exp_rpow, exp_rpow, exp_mul_exp]
  exact exp_mono (by linarith [unit_pos])
end Score
open Score

theorem toCount : ToCount := fun mix g hg C w T w0 w1 hT => by
  obtain ⟨d, hd, hm⟩ := mix g hg
  have u0 := unit_pos
  have u1 := unit_le
  have ha : (1 : ℝ) < 2 ^ 14 := by norm_num
  have shape : (fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g)) <$> freeNoise = (unif (Fin (2 ^ 64))).bind fun k =>
      (padOf (lane padTable)).bind fun j => ((padOf (lane padTable)).map (T j k - ·)).map fun n : ℤ => n >>> (65 - g) := ext_mean fun φ => by
    simp only [freeNoise, mean_map', mean_bind', mean_pure', mean_bind, mean_map]
  refine ⟨by positivity, ?_⟩
  rw [shape]
  refine (ratio_after ha (renyi_bind_right ha _ fun k _ => (renyi_bind_le_mul ha _ _ fun j hj => (renyi_map ha ..).trans (first_pad _ _ ?_)).trans
    ((mul_le_mul_left (pad_order ha lane_order) _).trans_eq (exp_mul_exp ..))) (hm C w w0 w1)).trans (exp_mono (by linarith))
  have h1 := abs_lt.1 (hT j k (freeSize j hj) k.2)
  have h2 := abs_le.1 (hd k k.2)
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Ogive.Ints
