import Graupel.Adaptive.Keygen.Statement.Costs
import Graupel.Adaptive.Keys.Main
import Graupel.Adaptive.Whole.Witness.Bound
import Graupel.Keygen.Whole.Proof.Figures
/-! # Key generation under adaptive corruption: the calls of the solvers, and the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Real Finset Common Graupel.Proof.Two.Flood
open Graupel.Keygen.Whole (checks price Figure.up Figure.low)
open Graupel.Sizes (rejection_zero power_le)

theorem solvers_of (costs : Costs) : Solvers := fun T N loads D E F c A qH M h h1 h2 h3 counted => by
  have few := costs T N loads D E F c A qH M h counted
  obtain ⟨-, a, b⟩ := After.solver_costs E F T N c.late
  obtain ⟨d, e, f⟩ := b _ After.drawn _ _ _ h1 h2 h3 few
  have g := After.standard_solvers _ After.drawn E F T N _ _ _ c.late h1 h2 h3 few
  rw [show M + 1 + 1 = M + 2 from rfl] at f g
  exact ⟨@(a _).1, @(a _).2, @d, @e, @f, @g⟩

namespace Figure
theorem price_le {x a b : ℝ} (x0 : 0 ≤ x) (h : 1.194 * (x + 2 ^ (-134 : ℤ) * 1.625) ≤ 2 ^ a) (l : 0.01 + a * (639 / 640) ≤ b) :
    price x ≤ 2 ^ b := by
  have a' := Figure.up 12 (x := 0.13) (by norm_num) (by norm_num)
  have d := Figure.up 14 (x := 0.6) (by norm_num) (by norm_num)
  have e := two_le (x := -133.3) (-134) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f : exp (640 * 2 ^ (-11.87 : ℝ)) ≤ 1.194 := by
    refine (exp_le_exp.2 (show _ ≤ (0.1766 : ℝ) by norm_num at a' ⊢; linarith)).trans ?_
    have := exp_bound' (x := 0.1766) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have g : exp (640 * 2 ^ (-11.87 : ℝ)) * (x + 2 ^ (-133.3 : ℝ)) ≤ 2 ^ a :=
    (mul_le_mul f (add_le_add le_rfl e) (by positivity) (by norm_num)).trans h
  have k : exp (2 ^ (-13.4 : ℝ)) ≤ 2 ^ (0.01 : ℝ) := by
    rw [rpow_def_of_pos two_pos 0.01]; refine exp_le_exp.2 ?_
    norm_num at d ⊢; linarith [log_two_gt_d9]
  refine (mul_le_mul k (rpow_le_rpow (by positivity) g (by norm_num)) (by positivity) (by positivity)).trans ?_
  rw [← rpow_mul two_pos.le, ← rpow_add two_pos]
  exact rpow_le_rpow_of_exponent_le one_le_two l
theorem checks_le {n : ℝ} (h : n ≤ 2 ^ 256) : checks n ≤ 2 ^ (-131 : ℤ) * 1.4143 :=
  (Keygen.Whole.figures.1 n h).trans (two_le (x := -130.5) (-131) 1 2 1.4143 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem bound_nonneg {n ε : ℝ} (n0 : 0 ≤ n) (ε0 : 0 ≤ ε) : 0 ≤ bound n ε (n / 2 ^ 256) 0 0 := by
  rw [bound, rejection_zero]; positivity
theorem calls_nonneg (q m : ℕ) : 0 ≤ calls q m := by unfold calls; positivity
/-- The term of one uploader. -/
def one (qH : ℕ) : ℝ := let n := calls (qH + 6 * 2 ^ 64) (2 ^ 64 + 1)
  checks ((qH : ℝ) + 6 * (2 ^ 64 : ℕ)) + price (bound n (2 ^ (-130.91 : ℝ)) (n / 2 ^ 256) 0 0)
theorem few : one (2 ^ 84) ≤ 2 ^ (-129.3 : ℝ) := by
  have a := Graupel.Sizes.least_le
  have e := two_le (x := -130.91) (-131) 9 100 1.0644 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n : calls (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1 / 2 ^ 159 ∧
      calls (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [calls]
  have n0 := calls_nonneg (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 84 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-131 : ℤ) * 1.0882 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -130.37) (b := -130.15) (bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -130.37) (-131) 63 100 1.547 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -130.15) (-131) 17 20 1.803 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -129.3) (-130) 7 10 1.624 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem many : one (2 ^ 128) ≤ 2 ^ (-124.8 : ℝ) := by
  have a := Graupel.Sizes.least_le; have e := Sizes.error_le'
  have n : calls (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ 1.0001 / 2 ^ 127 ∧
      calls (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by norm_num [calls]
  have n0 := calls_nonneg (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1)
  have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (calls (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤
      2 ^ (-126 + 1 / 9 : ℝ) :=
    power_le (a := -126 + 1 / 14) (by positivity) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a) (by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : bound (calls (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1)) (2 ^ (-130.91 : ℝ)) (calls (2 ^ 128 + 6 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256) 0 0 ≤
      2 ^ (-126 : ℤ) * 1.6146 := by
    rw [bound, rejection_zero, zero_add]
    exact (add_le_add (add_le_add n.1 e) (u.trans d)).trans (by norm_num)
  have p := price_le (a := -125.04) (b := -124.83) (bound_nonneg n0 (by positivity))
    (((mul_le_mul_of_nonneg_left (add_le_add s le_rfl) (by norm_num)).trans (by norm_num)).trans
      (le_two (x := -125.04) (-126) 24 25 1.945 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  have r := two_le (x := -124.83) (-125) 17 100 1.1251 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ((add_le_add (checks_le (by norm_num)) (p.trans r)).trans (by norm_num)).trans
    (le_two (x := -124.8) (-125) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem times {T : ℕ} {k a b c : ℝ} (t : (T : ℝ) ≤ 2 ^ k) (ha : a = k + -129.3) (hb : b = k + -124.8) (hc : c = 2 ^ (-130.91 : ℝ)) :
    size T (2 ^ 84) (2 ^ 64) c ≤ 2 ^ a ∧ size T (2 ^ 128) (2 ^ 64) c ≤ 2 ^ b := by
  subst ha hb hc
  rw [rpow_add two_pos, rpow_add two_pos]
  exact ⟨(mul_le_mul_of_nonneg_left few T.cast_nonneg).trans (mul_le_mul_of_nonneg_right t (by positivity)),
    (mul_le_mul_of_nonneg_left many T.cast_nonneg).trans (mul_le_mul_of_nonneg_right t (by positivity))⟩
theorem small : Small := by
  simp only [Small, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨times (k := 1) (by norm_num) (by norm_num) (by norm_num) rfl, times (k := 4.1) ?_ (by norm_num) (by norm_num) rfl,
    times (k := 6.1) ?_ (by norm_num) (by norm_num) rfl, times (k := 7) (by norm_num) (by norm_num) (by norm_num) rfl⟩
  · exact le_trans (by norm_num) (le_two (x := 4.1) 4 1 10 1.0625 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact le_trans (by norm_num) (le_two (x := 6.1) 6 1 10 1.046875 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem reads : Reads := fun T N loads D E F c A qH M ε hT zero => by
  rw [sum_congr rfl fun h _ => by
    obtain ⟨a, b, d, e, f⟩ := zero h
    simp only [After.limit, a, b, d, e, f, mul_zero, zero_add]
    rfl, sum_const, Fin.card_filter_val_lt, min_eq_right hT, nsmul_eq_mul, size]
theorem price_nonneg {x : ℝ} (x0 : 0 ≤ x) : 0 ≤ price x := by unfold price; positivity
theorem checks_ge {n : ℝ} (n0 : 0 ≤ n) : 2 ^ (-130.8 : ℝ) ≤ checks n := by
  have a := two_le (x := -130.8) (-131) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (-131 : ℤ) * 1.149 ≤ 2 / Keygen.Checks.P' ^ 3 := by norm_num [Keygen.Checks.P']
  unfold checks
  refine (a.trans b).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  exact le_add_of_nonneg_right (by positivity)
theorem one_le_price {x : ℝ} (h : 1 ≤ x) : 1 ≤ price x :=
  one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_rpow (one_le_mul_of_one_le_of_one_le
    (one_le_exp (by positivity)) (le_add_of_le_of_nonneg h (by positivity))) (by norm_num))
theorem one_le_size {T qH M : ℕ} (hT : 1 ≤ T) (n : 1 ≤ calls (qH + 6 * M) (M + 1) / 2 ^ 256) : 1 ≤ size T qH M 0 := by
  have n0 := calls_nonneg (qH + 6 * M) (M + 1)
  refine one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT) (le_add_of_nonneg_of_le
    (le_trans (by positivity) (checks_ge (by positivity))) (one_le_price ?_))
  generalize calls (qH + 6 * M) (M + 1) = k at n n0 ⊢
  rw [bound, rejection_zero]
  have p : 0 ≤ (1.048 * (0 + k / 2 ^ 255 + 2 ^ (-136.6 : ℝ))) ^ (4095 / 4096 : ℝ) := by clear n; positivity
  linarith
theorem guessed : 1 ≤ calls (2 ^ 255 + 6 * 0) (0 + 1) / 2 ^ 256 := by norm_num [calls]
theorem limits : Limits :=
  ⟨fun T qH M ε ε0 => mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (checks_ge (by positivity))
    (price_nonneg (bound_nonneg (calls_nonneg ..) ε0))) T.cast_nonneg, fun _ hT => one_le_size hT guessed⟩
end Figure
theorem figures : Figures := ⟨Figure.reads, Figure.small, Figure.limits⟩
end Graupel.Adaptive.Keygen
