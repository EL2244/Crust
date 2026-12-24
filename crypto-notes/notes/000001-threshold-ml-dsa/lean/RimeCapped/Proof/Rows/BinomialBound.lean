import RimeCapped.Proof.Rows.Plan
/-! # Chernoff's bound on a binomial tail, and a product of two powers in fixed point -/
namespace RimeCapped.Rows
open Real Finset Num
open Common.Smoothing (force force_eq)

theorem binomial_nonneg (n c : ℕ) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : 0 ≤ binomial n c p :=
  sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

/-- Chernoff's bound, for any slope t in (0, 1]. -/
theorem binomial_le (n c : ℕ) {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) :
    binomial n c p ≤ t⁻¹ ^ c * (1 - p + p * t) ^ n := by
  have q0 : 0 ≤ 1 - p := by linarith
  have key : t ^ c * binomial n c p ≤ (1 - p + p * t) ^ n := by
    rw [add_comm, add_pow, binomial, mul_sum]
    calc ∑ k ∈ range (c + 1), t ^ c * (n.choose k * p ^ k * (1 - p) ^ (n - k))
        ≤ ∑ k ∈ range (c + 1), (p * t) ^ k * (1 - p) ^ (n - k) * n.choose k := sum_le_sum fun k hk => by
          have h : t ^ c ≤ t ^ k := pow_le_pow_of_le_one t0.le t1 (Nat.lt_succ_iff.1 (mem_range.1 hk))
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
          rw [mul_pow]; ring
      _ ≤ ∑ k ∈ range (max c n + 1), (p * t) ^ k * (1 - p) ^ (n - k) * n.choose k :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => by positivity
      _ = _ := by
          symm
          refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
          rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  exact key

/-- A product in the unit 2^-640, rounded up. -/
def times (a b : ℕ) : ℕ := (a * b) >>> 640 + 1
theorem le_times {a b : ℕ} {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hx : x ≤ a / 2 ^ 640) (hy : y ≤ b / 2 ^ 640) :
    x * y ≤ (times a b : ℝ) / 2 ^ 640 := (mul_le_mul hx hy y0 (x0.trans hx)).trans (mul_le_shift 640 a b)

/-- An upper bound on x^c y^n for exponents of at most k bits. Both powers are built together, so the values stay moderate. -/
def joint (x y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 2 ^ 640
  | k + 1, c, n => force (c / 2) fun c' => force (n / 2) fun n' => force (joint x y k c' n') fun h => force (times h h) fun a =>
    force (if c % 2 = 1 then times a x else a) fun a => if n % 2 = 1 then times a y else a
theorem one_le_unit (k : ℕ) : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / 2 ^ k := by rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
theorem le_joint {x y : ℕ} {X Y : ℝ} (x0 : 0 ≤ X) (y0 : 0 ≤ Y) (hx : X ≤ x / 2 ^ 640) (hy : Y ≤ y / 2 ^ 640) :
    ∀ k c n : ℕ, c < 2 ^ k → n < 2 ^ k → X ^ c * Y ^ n ≤ (joint x y k c n : ℝ) / 2 ^ 640
  | 0, c, n, hc, hn => by
    obtain rfl : c = 0 := by omega
    obtain rfl : n = 0 := by omega
    rw [pow_zero, pow_zero, mul_one]; exact one_le_unit 640
  | k + 1, c, n, hc, hn => by
    have ih := le_joint x0 y0 hx hy k (c / 2) (n / 2) (by rw [pow_succ] at hc; omega) (by rw [pow_succ] at hn; omega)
    have z : 0 ≤ X ^ (c / 2) * Y ^ (n / 2) := by positivity
    have sq := le_times z z ih ih
    have e : X ^ c * Y ^ n = X ^ (c / 2) * Y ^ (n / 2) * (X ^ (c / 2) * Y ^ (n / 2)) * X ^ (c % 2) * Y ^ (n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod c 2, ← Nat.div_add_mod n 2]
      ring
    rw [e, joint]
    simp only [force_eq]
    have s0 := mul_nonneg z z
    generalize X ^ (c / 2) * Y ^ (n / 2) * (X ^ (c / 2) * Y ^ (n / 2)) = S at sq s0
    generalize times (joint x y k (c / 2) (n / 2)) (joint x y k (c / 2) (n / 2)) = a at sq
    have h1 : S * X ^ (c % 2) ≤ ((if c % 2 = 1 then times a x else a : ℕ) : ℝ) / 2 ^ 640 := by
      split_ifs with h
      · rw [h, pow_one]; exact le_times s0 x0 sq hx
      · rw [show c % 2 = 0 by omega, pow_zero, mul_one]; exact sq
    have s1 : 0 ≤ S * X ^ (c % 2) := by positivity
    generalize (if c % 2 = 1 then times a x else a : ℕ) = b at h1
    split_ifs with h
    · rw [h, pow_one]; exact le_times s1 y0 h1 hy
    · rw [show n % 2 = 0 by omega, pow_zero, mul_one]; exact h1

/-- A rational number in the unit 2^-640, rounded up. -/
def units (x : ℚ) : ℕ := (x * 2 ^ 640).ceil.toNat
theorem le_units_aux (k : ℕ) (x : ℚ) : (x : ℝ) ≤ ((x * 2 ^ k).ceil.toNat : ℝ) / 2 ^ k := by
  have c : x * 2 ^ k ≤ ((x * 2 ^ k).ceil.toNat : ℕ) :=
    Rat.le_ceil.trans (by rw [← Int.cast_natCast]; exact Int.cast_le.2 (Int.self_le_toNat _))
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast c
theorem le_units (x : ℚ) : (x : ℝ) ≤ (units x : ℝ) / 2 ^ 640 := le_units_aux 640 x

/-- The best slope, kept inside (0, 1]. -/
def slope (n c : ℕ) (p : ℚ) : ℚ := max (1 / 2 ^ 200) (min 1 (c * (1 - p) / ((n - c) * p)))
def tailUp (n c : ℕ) (p : ℚ) : ℚ := fix (slope n c p) fun t => force (units t⁻¹) fun x => force (units (1 - p + p * t)) fun y =>
  mkRat (joint x y 32 c n) (2 ^ 640)
theorem binomial_le_tailUp {n c : ℕ} {p : ℚ} (hc : c < 2 ^ 32) (hn : n < 2 ^ 32) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    binomial n c p ≤ tailUp n c p := by
  have t0 : 0 < slope n c p := lt_max_of_lt_left (by positivity)
  have t1 : slope n c p ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  simp only [tailUp, fix_eq, force_eq]
  generalize slope n c p = t at t0 t1
  have t0' : (0 : ℝ) < t := by exact_mod_cast t0
  have p0' : (0 : ℝ) ≤ p := by exact_mod_cast p0
  have p1' : (p : ℝ) ≤ 1 := by exact_mod_cast p1
  rw [cast_unit]
  refine (binomial_le n c p0' p1' t0' (by exact_mod_cast t1)).trans (le_joint (by positivity) ?_ ?_ ?_ 32 c n hc hn)
  · nlinarith
  · simpa only [Rat.cast_inv] using le_units t⁻¹
  · simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one] using le_units (1 - p + p * t)
end RimeCapped.Rows
