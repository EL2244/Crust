import Graupel.Proof.Delivery.HintMorePlan
import Graupel.Proof.Delivery.HintSmoothNum
/-! # Graupel: the parabolas over the key for the larger factor, for the bound and for its square -/
set_option exponentiation.threshold 500
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common
open scoped BigOperators

namespace Order
/-- The differences of the second table. -/
def steps₂ : List ℕ := [9345127, 95719, 98265, 95963, 98525, 96146, 98725, 96268, 98863, 96327, 98938, 96324, 98948, 96255, 98894, 96121,
  98774, 95921, 98586, 95654, 98332, 95318, 98008, 94915, 97616, 94441, 97154, 93899, 96621, 93287, 96019, 92603,
  95345, 91850, 94600, 91025, 93784, 90129, 92897, 89163, 91937, 88126, 90907, 87018, 89805, 85840, 88633, 84591,
  87391, 83273, 86077, 81886, 84695, 80430, 83244, 78907, 81724, 77316, 80138, 75660, 78485, 73937, 76767, 72151,
  74984, 70302, 73138, 68392, 71230, 66421, 69261, 64391, 67233, 62304, 65147, 60160, 63006, 57962, 60810, 55712,
  58560, 53411, 56260, 51061, 53911, 48663, 51515, 46221, 49073, 43736, 46588, 41210, 44062, 38645, 41498, 36043,
  38898, 33407, 36262, 30740, 33595, 28043, 30898, 25319, 28174, 22571, 25425, 19800, 22654, 17010, 19864, 14202,
  17057, 11380, 14235, 8546, 11401, 5703, 8558, 2854, 5709, 0, 2854]
theorem steps₂_sum : ∀ d ≤ 122, (steps₂.take (d + 1)).sum = More.table.getD d 0 := by decide +kernel
theorem steps₂_length : steps₂.length = 122 + 1 := by decide +kernel
theorem steps₂_total : steps₂.sum = 17396356 := by decide +kernel
theorem tabled_le (d : ℕ) : More.tabled More.table d ≤ (steps₂.take (d + 1)).sum / 10 ^ 12 := by
  rw [More.tabled, ← steps₂_sum _ (min_le_right d 122)]
  rcases le_total d 122 with hd | hd
  · rw [min_eq_left hd]
  · rw [min_eq_right hd, List.take_of_length_le steps₂_length.le, List.take_of_length_le (steps₂_length.le.trans (by omega))]
/-- The parabola at the point 512 (i - 288), with room for the chord. -/
def UnderLine₂ (i v : ℕ) : Bool := 64 * 10 ^ 8 * v + 8380417 * 32 ^ 49 * 52886 * 512 ^ 2 ≤
  8380417 * 32 ^ 49 * (4 * 30262 * 10 ^ 9 + 52886 * 512 ^ 2 * 4 * (i - 288 + (288 - i)) ^ 2)
theorem checkedLine₂ : allPass UnderLine₂ (2 * 288 + 1) 0 (step^[49] (start (hingeN steps₂ 0) (288 + 392))) := by
  decide +kernel
theorem line_le₂ (x : ℝ) : 16 / q / 10 ^ 12 * spread^[49] (boundOf steps₂) x ≤ More.alpha + More.beta * x ^ 2 := by
  have pos : (0 : ℝ) ≤ 16 / q / 10 ^ 12 := by positivity
  refine parabola ((boundOf_cvx _).iterate 49) pos (by rw [More.beta]; norm_num) 288 (fun i hi => ?_) (fun x far => ?_) x
  · obtain ⟨v, b, a, sq⟩ := knot_of (fun u n h => (boundOf_cast steps₂ u n h).le) 288
      (fun n hn => (hingeN_le _ n).trans (by rw [steps₂_total]; omega)) checkedLine₂ i hi
    rw [UnderLine₂, decide_eq_true_iff] at b
    have b' : (64 * 10 ^ 8 * v + 8380417 * 32 ^ 49 * 52886 * 512 ^ 2 : ℝ) ≤
        8380417 * 32 ^ 49 * (4 * 30262 * 10 ^ 9 + 52886 * 512 ^ 2 * 4 * ((i : ℝ) - (288 : ℕ)) ^ 2) := by
      rw [← sq]; exact_mod_cast b
    rw [More.alpha, More.beta, mul_pow]
    generalize spread^[49] (boundOf steps₂) (512 * ((i : ℝ) - (288 : ℕ))) = H at a ⊢
    generalize ((i : ℝ) - (288 : ℕ)) ^ 2 = K at b' ⊢
    simp only [q]
    push_cast
    linarith
  · have line := spread_line (f := boundOf steps₂) (s := steps₂.sum) (a := 286) (Nat.cast_nonneg _)
      (fun y => hinge_line steps₂ le_rfl (by positivity)) 49 x
    rw [steps₂_total] at line
    refine (mul_le_mul_of_nonneg_left line pos).trans ?_
    rw [← sq_abs x, More.alpha, More.beta]
    generalize |x| = y at far
    simp only [q]
    push_cast at far ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 far) (sub_nonneg.2 far)]
theorem smoothBy : More.SmoothBy (More.tabled More.table) More.alpha More.beta := fun c i x hc => by
  have key := below (g := fun w => 10 ^ 12 * climb (More.tabled More.table) (|w| + 260)) (boundOf_cvx steps₂)
    (fun u w near => climb_near tabled_le near) hc i x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 16 / q / 10 ^ 12 by positivity)).trans (line_le₂ x))
  rw [mul_expect]
  exact le_of_eq (expect_congr rfl fun t _ => by ring)

/-- The parabola at the point 512 (i - 528), with room for the chord. -/
def UnderSquare (i v : ℕ) : Bool := 10240 * v + 8380417 ^ 2 * 32 ^ 49 * 11054 * 512 ^ 2 ≤
  8380417 ^ 2 * 32 ^ 49 * (4 * 14468 * 10 ^ 8 + 11054 * 512 ^ 2 * 4 * (i - 528 + (528 - i)) ^ 2)
theorem checkedSquare :
    allPass UnderSquare (2 * 528 + 1) 0 (step^[49] (start (fun n => hingeN steps₂ 0 n ^ 2) (528 + 392))) := by
  decide +kernel
/-- Beyond its first three cells the bound lies below the line of the last slope through 0. -/
theorem square_bound (u : ℝ) : boundOf steps₂ u ^ 2 ≤ 17396356 ^ 2 * u ^ 2 + (9539111 * 1533) ^ 2 := by
  have split : steps₂ = 9345127 :: 95719 :: 98265 :: steps₂.drop 3 := by decide +kernel
  have rest := hinge_le (steps₂.drop 3) (0 + 511 + 511 + 511) (|u| + 286)
  rw [show (steps₂.drop 3).sum = 7857245 by decide +kernel] at rest
  have pos := hinge_nonneg steps₂ 0 (|u| + 286)
  have size := abs_nonneg u
  have three : boundOf steps₂ u ≤ 9539111 * (|u| + 286) + 7857245 * max 0 (|u| + 286 - (0 + 511 + 511 + 511)) := by
    have a : max 0 (|u| + 286 - 0) ≤ |u| + 286 := max_le (by linarith) (by linarith)
    have b : max 0 (|u| + 286 - (0 + 511)) ≤ |u| + 286 := max_le (by linarith) (by linarith)
    have c : max 0 (|u| + 286 - (0 + 511 + 511)) ≤ |u| + 286 := max_le (by linarith) (by linarith)
    rw [boundOf, split, hinge, hinge, hinge]
    push_cast at rest ⊢
    linarith
  rw [← boundOf] at pos
  rw [← sq_abs u]
  generalize boundOf steps₂ u = b at pos three
  rcases le_total (|u| + 286 - (0 + 511 + 511 + 511)) 0 with h | h
  · rw [max_eq_left h] at three
    have := pow_le_pow_left₀ pos (show b ≤ 9539111 * 1533 by linarith) 2
    nlinarith [sq_nonneg |u|]
  · rw [max_eq_right h] at three
    have := pow_le_pow_left₀ pos (show b ≤ 17396356 * |u| by linarith) 2
    rw [mul_pow] at this
    linarith [sq_nonneg (9539111 * 1533 : ℝ)]
theorem square_le (x : ℝ) :
    (16 / q / 10 ^ 12) ^ 2 * spread^[49] (fun u => boundOf steps₂ u ^ 2) x ≤ More.alpha₂ + More.beta₂ * x ^ 2 := by
  have pos : (0 : ℝ) ≤ (16 / q / 10 ^ 12) ^ 2 := by positivity
  refine parabola (((boundOf_cvx _).sq fun _ => hinge_nonneg ..).iterate 49) pos (by rw [More.beta₂]; norm_num) 528
    (fun i hi => ?_) (fun x far => ?_) x
  · obtain ⟨v, b, a, sq⟩ := knot_of (f := fun u => boundOf steps₂ u ^ 2) (g := fun n => hingeN steps₂ 0 n ^ 2)
      (fun u n h => by rw [boundOf_cast steps₂ u n h, Nat.cast_pow]) 528
      (fun n hn => (Nat.pow_le_pow_left ((hingeN_le _ n).trans (show _ ≤ 2 ^ 50 by rw [steps₂_total]; omega)) 2).trans_eq
        (by norm_num)) checkedSquare i hi
    rw [UnderSquare, decide_eq_true_iff] at b
    have b' : (10240 * v + 8380417 ^ 2 * 32 ^ 49 * 11054 * 512 ^ 2 : ℝ) ≤
        8380417 ^ 2 * 32 ^ 49 * (4 * 14468 * 10 ^ 8 + 11054 * 512 ^ 2 * 4 * ((i : ℝ) - (528 : ℕ)) ^ 2) := by
      rw [← sq]; exact_mod_cast b
    rw [More.alpha₂, More.beta₂, mul_pow 512]
    generalize spread^[49] (fun u => boundOf steps₂ u ^ 2) (512 * ((i : ℝ) - (528 : ℕ))) = H at a ⊢
    generalize ((i : ℝ) - (528 : ℕ)) ^ 2 = K at b' ⊢
    simp only [q]
    push_cast
    linarith
  · refine (mul_le_mul_of_nonneg_left (spread_square square_bound 49 x) pos).trans ?_
    push_cast at far
    have := pow_le_pow_left₀ (by norm_num) far 2
    rw [sq_abs] at this
    rw [More.alpha₂, More.beta₂]
    generalize x ^ 2 = y at this
    simp only [q]
    push_cast
    linarith
theorem squareBy : More.SquareBy (More.tabled More.table) More.alpha₂ More.beta₂ := fun c i x hc => by
  have key := below (g := fun w => (10 ^ 12 * climb (More.tabled More.table) (|w| + 260)) ^ 2)
    ((boundOf_cvx steps₂).sq fun _ => hinge_nonneg ..) (fun u w near => pow_le_pow_left₀
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by rw [More.tabled]; positivity)) (climb_near tabled_le near) 2) hc i x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ (16 / q / 10 ^ 12) ^ 2 by positivity)).trans (square_le x))
  rw [mul_expect]
  exact le_of_eq (expect_congr rfl fun t _ => by ring)
end Order

theorem More.smooths : More.Smooths := ⟨Order.smoothBy, Order.squareBy⟩
end Graupel.Luck.Hint
