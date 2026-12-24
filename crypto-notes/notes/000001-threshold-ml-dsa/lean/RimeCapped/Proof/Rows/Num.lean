import Common.Smoothing.Proof.Compute
/-! # Rational bounds on exponentials and roots that the kernel can compute -/
namespace RimeCapped.Num
open Real
open Common.Smoothing (force force_eq)

/-- Evaluates a rational number before it is used. -/
def fix {α : Type} (x : ℚ) (k : ℚ → α) : α :=
  match x.num with
  | .ofNat n => force n fun n => force x.den fun d => k (mkRat (.ofNat n) d)
  | .negSucc n => force n fun n => force x.den fun d => k (mkRat (.negSucc n) d)
theorem fix_eq {α : Type} (x : ℚ) (k : ℚ → α) : fix x k = k x := by
  unfold fix
  split <;> rename_i n h <;> simp only [force_eq] <;> rw [← h, Rat.mkRat_self]

/-- The next multiple of 2^-640, upward and downward. -/
def up (x : ℚ) : ℚ := mkRat (x * 2 ^ 640).ceil (2 ^ 640)
def down (x : ℚ) : ℚ := mkRat (x * 2 ^ 640).floor (2 ^ 640)
theorem le_up (x : ℚ) : x ≤ up x := by
  rw [up, Rat.mkRat_eq_div, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity)]; exact Rat.le_ceil
theorem down_le (x : ℚ) : down x ≤ x := by
  rw [down, Rat.mkRat_eq_div, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]; exact Rat.floor_le _

/-- Squares k times, in the unit 2^-640, rounding up. -/
def squares : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => force ((a * a) >>> 640 + 1) (squares k)
theorem mul_le_shift (n a b : ℕ) : (a : ℝ) / 2 ^ n * (b / 2 ^ n) ≤ (((a * b) >>> n + 1 : ℕ) : ℝ) / 2 ^ n := by
  have h : a * b ≤ ((a * b) >>> n + 1) * 2 ^ n := by
    rw [Nat.shiftRight_eq_div_pow, mul_comm _ (2 ^ n)]; exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have h' : (a : ℝ) * b ≤ (((a * b) >>> n + 1 : ℕ) : ℝ) * 2 ^ n := by exact_mod_cast h
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) p]
  nlinarith
theorem pow_le_squares : ∀ (k a : ℕ) (y : ℝ), 0 ≤ y → y ≤ a / 2 ^ 640 → y ^ 2 ^ k ≤ (squares k a : ℝ) / 2 ^ 640
  | 0, _, _, _, h => by rwa [pow_zero, pow_one]
  | k + 1, a, y, h0, h => by
    rw [squares, force_eq, pow_succ', pow_mul]
    exact pow_le_squares k _ _ (by positivity)
      ((by rw [sq]; exact mul_le_mul h h h0 (h0.trans h) : y ^ 2 ≤ _).trans (mul_le_shift 640 a a))
theorem exp_le_start (n k : ℕ) {x : ℚ} (h : x < 2 ^ k) : exp (x / 2 ^ k) ≤ ((2 ^ n / (1 - x / 2 ^ k) : ℚ).ceil.toNat : ℝ) / 2 ^ n := by
  have h1 : (0 : ℚ) < 1 - x / 2 ^ k := by rw [sub_pos, div_lt_one (by positivity)]; exact h
  have h2 : (0 : ℝ) < 1 - x / 2 ^ k := by exact_mod_cast h1
  have c : (2 ^ n / (1 - x / 2 ^ k) : ℚ) ≤ ((2 ^ n / (1 - x / 2 ^ k) : ℚ).ceil.toNat : ℕ) :=
    Rat.le_ceil.trans (by rw [← Int.cast_natCast]; exact Int.cast_le.2 (Int.self_le_toNat _))
  have c' : (2 ^ n / (1 - x / 2 ^ k) : ℝ) ≤ ((2 ^ n / (1 - x / 2 ^ k) : ℚ).ceil.toNat : ℕ) := by exact_mod_cast c
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ p]
  refine le_trans ?_ c'
  rw [le_div_iff₀ h2]
  generalize (x / 2 ^ k : ℝ) = y at *
  have m : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
  nlinarith
theorem exp_le_squares (k : ℕ) {x : ℚ} (h : x < 2 ^ k) :
    exp x ≤ (squares k (2 ^ 640 / (1 - x / 2 ^ k) : ℚ).ceil.toNat : ℝ) / 2 ^ 640 := by
  have e : exp x = exp (x / 2 ^ k) ^ 2 ^ k := by rw [← exp_nat_mul]; congr 1; push_cast; field_simp
  rw [e]; exact pow_le_squares k _ _ (exp_pos _).le (exp_le_start 640 k h)
theorem cast_unit (a n : ℕ) : ((mkRat a (2 ^ n) : ℚ) : ℝ) = a / 2 ^ n := by rw [Rat.mkRat_eq_div]; push_cast; rfl

/-- An upper bound on exp x, with a relative error of about x²/2^65 and an absolute error near 2^-640. -/
def expUp (x : ℚ) : ℚ := mkRat (squares 64 (2 ^ 640 / (1 - x / 2 ^ 64)).ceil.toNat) (2 ^ 640)
theorem exp_le_expUp {x : ℚ} (h : x < 2 ^ 64) : exp x ≤ expUp x := by rw [expUp, cast_unit]; exact exp_le_squares 64 h
/-- The same for a real number below a rational one. -/
theorem exp_le_of_le {y : ℝ} {x : ℚ} (hy : y ≤ x) (h : x < 2 ^ 64) : exp y ≤ expUp x := (exp_le_exp.2 hy).trans (exp_le_expUp h)
/-- A lower bound on exp x. -/
def expDown (x : ℚ) : ℚ := (expUp (-x))⁻¹
theorem expDown_le {x : ℚ} (h : -x < 2 ^ 64) : (expDown x : ℝ) ≤ exp x := by
  have := exp_le_expUp h
  rw [Rat.cast_neg, exp_neg] at this
  rw [expDown, Rat.cast_inv]
  exact inv_le_of_inv_le₀ (exp_pos _) this

/-- Newton's steps towards the integer root. -/
def newton (X : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => force ((y + X / y) / 2) (newton X k)
/-- A multiple of 2^-100 near the root of x. -/
def near (x : ℚ) : ℚ := force (x * 4 ^ 100).floor.toNat fun X => mkRat (newton X 14 (2 ^ (X.log2 / 2 + 1))) (2 ^ 100)
/-- Bounds on the root of x, within about 2^-99. -/
def sqrtUp (x : ℚ) : ℚ := fix (near x + 1 / 2 ^ 100) fun r => if 0 ≤ r ∧ x ≤ r ^ 2 then r else 1 + |x|
def sqrtDown (x : ℚ) : ℚ := fix (near x - 1 / 2 ^ 100) fun r => if r ^ 2 ≤ x then r else 0
theorem sqrt_le_sqrtUp (x : ℚ) : √x ≤ sqrtUp x := by
  rw [sqrtUp, fix_eq]
  split_ifs with h
  · exact sqrt_le_iff.2 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · push_cast
    exact sqrt_le_iff.2 ⟨by positivity, by nlinarith [le_abs_self (x : ℝ), abs_nonneg (x : ℝ)]⟩
theorem sqrtDown_le (x : ℚ) : (sqrtDown x : ℝ) ≤ √x := by
  rw [sqrtDown, fix_eq]
  split_ifs with h
  · exact le_sqrt_of_sq_le (by exact_mod_cast h)
  · simp

/-- Bounds on π and on the logarithm of 2. -/
def piDown : ℚ := 3.14159265358979323846
def piUp : ℚ := 3.14159265358979323847
def lnTwoDown : ℚ := 0.6931471803
def lnTwoUp : ℚ := 0.6931471808
theorem piDown_le : (piDown : ℝ) ≤ π := by have := pi_gt_d20; unfold piDown; norm_num at this ⊢; linarith
theorem le_piUp : π ≤ (piUp : ℝ) := by have := pi_lt_d20; unfold piUp; norm_num at this ⊢; linarith
theorem lnTwoDown_le : (lnTwoDown : ℝ) ≤ log 2 := by have := log_two_gt_d9; unfold lnTwoDown; norm_num at this ⊢; linarith
theorem le_lnTwoUp : log 2 ≤ (lnTwoUp : ℝ) := by have := log_two_lt_d9; unfold lnTwoUp; norm_num at this ⊢; linarith

example : expUp 1 < 2.7182818284590453 ∧ 2.718281828459045 < expDown 1 ∧ expUp (-300) < 5.1483e-131 ∧ sqrtUp 2 < 1.41421356237309505 ∧
    1.41421356237309504 < sqrtDown 2 ∧ sqrtUp 1e-6 < 0.0010000001 := by decide +kernel
end RimeCapped.Num
