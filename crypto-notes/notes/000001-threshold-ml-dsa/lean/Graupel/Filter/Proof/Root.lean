import Graupel.Filter.Proof.Moments
/-! # The chance that |c(ζ)|² reaches 391.99, by a square that lies above the indicator -/
namespace Graupel.Filter
open Finset Common.Challenge
set_option linter.constructorNameAsVariable false

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | x :: p, y :: q => (x + y) :: padd p q
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: p, q => padd (q.map (x * ·)) (0 :: pmul p q)
/-- The polynomial with the coefficients b, at the polynomial s. -/
def pcomp : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: b, s => padd [x] (pmul (pcomp b s) s)
noncomputable def ev (p : List ℤ) (t : ℝ) : ℝ := p.foldr (fun x acc => x + t * acc) 0
theorem ev_cons (x p t) : ev (x :: p) t = x + t * ev p t := rfl
theorem ev_nil (t) : ev [] t = 0 := rfl
theorem ev_add : ∀ p q t, ev (padd p q) t = ev p t + ev q t
  | [], q, t => by simp [padd, ev_nil]
  | _ :: _, [], t => by simp [padd, ev_nil]
  | x :: p, y :: q, t => by rw [padd, ev_cons, ev_cons, ev_cons, ev_add p q]; push_cast; ring
theorem ev_smul (x : ℤ) (q t) : ev (q.map (x * ·)) t = x * ev q t := by
  induction q with
  | nil => simp [ev_nil]
  | cons y q ih => rw [List.map_cons, ev_cons, ev_cons, ih]; push_cast; ring
theorem ev_mul (p q t) : ev (pmul p q) t = ev p t * ev q t := by
  induction p with
  | nil => simp [pmul, ev_nil]
  | cons x p ih => rw [pmul, ev_add, ev_smul, ev_cons, ev_cons, ih]; push_cast; ring
theorem ev_comp (b s t) : ev (pcomp b s) t = ev b (ev s t) := by
  induction b with
  | nil => rfl
  | cons x b ih => rw [pcomp, ev_add, ev_mul, ih, ev_cons, ev_cons, ev_nil]; ring
theorem ev_sum (p : List ℤ) (t) : ev p t = ∑ i ∈ range p.length, (p.getD i 0 : ℤ) * t ^ i := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [ev_cons, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)
theorem ev_nonneg {p : List ℤ} (h : ∀ x ∈ p, 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ev p t := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    exact add_nonneg (Int.cast_nonneg (h x List.mem_cons_self)) (mul_nonneg ht (ih fun y m => h y (List.mem_cons_of_mem _ m)))
def nodes : List ℤ := pmul [-505, 1] (pmul [-685, 1] (pmul [-910, 1] (pmul [-1160, 1] (pmul [-1430, 1] [-1750, 1]))))
def weights : List ℤ := [3684246274160696 * 10 ^ 38, 9583929390322222 * 10 ^ 34, 1111143061268716 * 10 ^ 31,
  7418634347797812 * 10 ^ 26, 3100350679942406 * 10 ^ 22, 8274905831761358 * 10 ^ 17, 1374619187663863 * 10 ^ 13,
  1297923178379805 * 10 ^ 8, 5329858701218414 * 10 ^ 2]
def above : List ℤ := padd [10 ^ 90] (pmul (pmul [-39199, 100] (pmul nodes nodes)) (pcomp weights [-39199, 100]))
def squared : List ℤ := pmul above above
theorem length_squared : squared.length = 43 := by decide +kernel
def check (n : ℤ) : Bool := forces squared fun g => force (n % base ^ 43) fun n => decide (10 ^ 5 * ∑ a ∈ range 43, g.getD a 0 *
  (a.factorial ^ 2 * (n / base ^ a % base)) * (scale ^ (2 * (42 - a)) : ℕ) ≤
    56 * (10 ^ 90) ^ 2 * (n / base ^ 0 % base) * (scale ^ 84 : ℕ))
theorem checked : atTop check = true := by decide +kernel
theorem top_le : 10 ^ 5 * ∑ a ∈ range 43, squared.getD a 0 * (a.factorial ^ 2 * top.getD a 0) *
    (scale ^ (2 * (42 - a)) : ℕ) ≤ 56 * (10 ^ 90) ^ 2 * top.getD 0 0 * (scale ^ 84 : ℕ) := by
  have := checked
  rw [atTop_eq, check, forces_eq, force_eq] at this
  simpa only [top_digit] using of_decide_eq_true this
theorem above_ge {t : ℝ} (h : 391.99 ≤ t) : (10 ^ 90) ^ 2 ≤ ev squared t := by
  have s : 0 ≤ ev [-39199, 100] t := by simp only [ev_cons, ev_nil]; push_cast; linarith
  have : (10 ^ 90 : ℝ) ≤ ev above t := by
    rw [above, ev_add, ev_mul, ev_mul, ev_mul, ev_comp, ev_cons, ev_nil]
    have := mul_nonneg (mul_nonneg s (mul_self_nonneg (ev nodes t))) (ev_nonneg (p := weights) (by decide +kernel) s)
    push_cast; linarith
  rw [squared, ev_mul, sq]; exact mul_self_le_mul_self (by positivity) this
open Classical in
theorem root_tail {ζ : ℂ} (hζ : ζ ^ 256 = -1) : (#{c ∈ ball 49 | 391.99 ≤ spec c ζ} : ℝ) ≤ 0.00056 * #(ball 49) := by
  let K : ℝ := (Nat.factorial 49 * scale ^ 84 : ℕ)
  have K0 : 0 < K := Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _))
  have m (a) (ha : a ∈ range 43) : K * ∑ c ∈ ball 49, spec c ζ ^ a =
      (a.factorial ^ 2 * top.getD a 0 : ℤ) * (scale ^ (2 * (42 - a)) : ℕ) := by
    have := mem_range.1 ha
    rw [← moments hζ this, mul_right_comm, ← Nat.cast_mul, mul_assoc, ← pow_add, show 2 * a + 2 * (42 - a) = 84 by omega]
  have low : (10 ^ 90) ^ 2 * (#{c ∈ ball 49 | 391.99 ≤ spec c ζ} : ℝ) ≤ ∑ c ∈ ball 49, ev squared (spec c ζ) := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun c _ => ?_
    split_ifs with h
    · simpa using above_ge h
    · rw [squared, ev_mul]; simpa using mul_self_nonneg _
  have all : K * ∑ c ∈ ball 49, ev squared (spec c ζ) = ((∑ a ∈ range 43, squared.getD a 0 *
      (a.factorial ^ 2 * top.getD a 0) * (scale ^ (2 * (42 - a)) : ℕ) : ℤ) : ℝ) := by
    simp only [ev_sum, length_squared]
    rw [sum_comm, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum, mul_left_comm, m a ha, Int.cast_mul (_ * _), Int.cast_mul (squared.getD a 0), Int.cast_natCast, mul_assoc]
  have zero := m 0 (by simp)
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul] at zero
  have check := (Int.cast_le (R := ℝ)).2 top_le
  rw [Int.cast_mul, ← all, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc _ _ (_ : ℝ), ← zero] at check
  push_cast at check
  refine le_of_mul_le_mul_left (a := K * (10 ^ 90) ^ 2) ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left low K0.le
  linarith
end Graupel.Filter
