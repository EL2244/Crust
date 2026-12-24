import Graupel.Proof.Delivery.HintSmoothNum
/-! # Graupel: over the key, the bound on one coefficient lies below a parabola -/
set_option exponentiation.threshold 500
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Luck.Hint.Order Order
open scoped BigOperators

namespace Order
/-- The differences of the table. -/
def steps : List ℕ := [4677361, 49694, 51036, 49860, 51210, 49993, 51354, 50094, 51463, 50163, 51540, 50197, 51583, 50197, 51591, 50163,
  51564, 50093, 51501, 49987, 51402, 49845, 51267, 49665, 51095, 49449, 50885, 49196, 50637, 48905, 50352, 48575,
  50028, 48208, 49666, 47803, 49265, 47359, 48825, 46877, 48347, 46356, 47831, 45796, 47276, 45199, 46681, 44564,
  46049, 43891, 45379, 43179, 44671, 42431, 43925, 41645, 43142, 40823, 42323, 39965, 41466, 39071, 40575, 38142,
  39647, 37179, 38685, 36182, 37689, 35152, 36660, 34088, 35599, 32994, 34505, 31869, 33381, 30714, 32227, 29530,
  31043, 28318, 29832, 27079, 28593, 25814, 27329, 24524, 26040, 23211, 24726, 21875, 23391, 20517, 22033, 19140,
  20656, 17743, 19260, 16328, 17846, 14898, 16416, 13453, 14970, 11994, 13512, 10522, 12040, 9041, 10558, 7549,
  9066, 6050, 7567, 4543, 6061, 3032, 4550, 1517, 3035, 0, 1517]
theorem steps_sum : ∀ d ≤ 122, (steps.take (d + 1)).sum = table.getD d 0 := by decide +kernel
theorem steps_length : steps.length = 122 + 1 := by decide +kernel
theorem slope_le (h : Envelope) (d : ℕ) : slope level d ≤ (steps.take (d + 1)).sum / 10 ^ 12 := by
  rcases le_total d 122 with hd | hd
  · rw [steps_sum d hd]; exact h d hd
  · have := h 122 le_rfl
    rw [← steps_sum 122 le_rfl, List.take_of_length_le steps_length.le] at this
    rw [List.take_of_length_le (steps_length.le.trans (by omega)), slope, Nat.sub_eq_zero_of_le hd]
    exact this
theorem steps_total : steps.sum = 8911965 := by decide +kernel
/-- The parabola at the point 512 (i - 288), with room for the chord. -/
def UnderLine (i v : ℕ) : Bool := 64 * 10 ^ 8 * v + 8380417 * 32 ^ 49 * 26861 * 512 ^ 2 ≤
  8380417 * 32 ^ 49 * (4 * 15254 * 10 ^ 9 + 26861 * 512 ^ 2 * 4 * (i - 288 + (288 - i)) ^ 2)
theorem checkedLine : allPass UnderLine (2 * 288 + 1) 0 (step^[49] (start (hingeN steps 0) (288 + 392))) := by
  decide +kernel
theorem line_le (x : ℝ) : 16 / q / 10 ^ 12 * spread^[49] (boundOf steps) x ≤ alpha + beta * x ^ 2 := by
  have pos : (0 : ℝ) ≤ 16 / q / 10 ^ 12 := by positivity
  refine parabola ((boundOf_cvx _).iterate 49) pos (by rw [beta]; norm_num) 288 (fun i hi => ?_) (fun x far => ?_) x
  · obtain ⟨v, b, a, sq⟩ := knot_of (fun u n h => (boundOf_cast steps u n h).le) 288
      (fun n hn => (hingeN_le _ n).trans (by rw [steps_total]; omega)) checkedLine i hi
    rw [UnderLine, decide_eq_true_iff] at b
    have b' : (64 * 10 ^ 8 * v + 8380417 * 32 ^ 49 * 26861 * 512 ^ 2 : ℝ) ≤
        8380417 * 32 ^ 49 * (4 * 15254 * 10 ^ 9 + 26861 * 512 ^ 2 * 4 * ((i : ℝ) - (288 : ℕ)) ^ 2) := by
      rw [← sq]; exact_mod_cast b
    rw [alpha, beta, mul_pow]
    generalize spread^[49] (boundOf steps) (512 * ((i : ℝ) - (288 : ℕ))) = H at a ⊢
    generalize ((i : ℝ) - (288 : ℕ)) ^ 2 = K at b' ⊢
    simp only [q]
    push_cast
    linarith
  · have line := spread_line (f := boundOf steps) (s := steps.sum) (a := 286) (Nat.cast_nonneg _)
      (fun y => hinge_line steps le_rfl (by positivity)) 49 x
    rw [steps_total] at line
    refine (mul_le_mul_of_nonneg_left line pos).trans ?_
    rw [← sq_abs x, alpha, beta]
    generalize |x| = y at far
    simp only [q]
    push_cast at far ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 far) (sub_nonneg.2 far)]
end Order

theorem smooths : Smooths := fun h c i x hc => by
  have key := below (g := fun w => 10 ^ 12 * climb (slope level) (|w| + 260)) (boundOf_cvx steps)
    (fun u w near => climb_near (slope_le h) near) hc i x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 16 / q / 10 ^ 12 by positivity)).trans (line_le x))
  rw [mul_expect]
  exact le_of_eq (expect_congr rfl fun t _ => by ring)
end Graupel.Luck.Hint
