import Ogive.Statement.Grid
import Ogive.Proof.Integers.Mul
/-! # The series of Exp, before the squarings -/
noncomputable section
namespace Ogive.Ints.Fx
open Finset
open scoped Nat

/-! ## Bounds on the integers -/
def ONE : ℕ := 2 ^ 127
theorem mul_comm' (a b : ℕ) : mul a b = mul b a := by
  unfold mul; rw [Nat.mul_comm (b / 2 ^ 64) (a % 2 ^ 64), Nat.mul_comm (b % 2 ^ 64) (a / 2 ^ 64), Nat.mul_right_comm 2]; omega
theorem mul_mono_left {a a' : ℕ} (b : ℕ) (h : a ≤ a') : mul a b ≤ mul a' b := by
  unfold mul
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : a / 2 ^ 64 ≤ a' / 2 ^ 64 := Nat.div_le_div_right h
  have p2 : a / 2 ^ 64 * (b % 2 ^ 64) / 2 ^ 63 ≤ a' / 2 ^ 64 * (b % 2 ^ 64) / 2 ^ 63 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h1)
  rcases h1.eq_or_lt with e | e
  · have p3 : a % 2 ^ 64 * (b / 2 ^ 64) / 2 ^ 63 ≤ a' % 2 ^ 64 * (b / 2 ^ 64) / 2 ^ 63 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    rw [e] at p2 ⊢; omega
  · have p1 : (a / 2 ^ 64 + 1) * (b / 2 ^ 64) ≤ a' / 2 ^ 64 * (b / 2 ^ 64) := Nat.mul_le_mul_right _ e
    have p3 : a % 2 ^ 64 * (b / 2 ^ 64) ≤ 2 ^ 64 * (b / 2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at p1
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
theorem mul_mono {a a' b b' : ℕ} (h : a ≤ a') (k : b ≤ b') : mul a b ≤ mul a' b' :=
  (mul_mono_left b h).trans (by rw [mul_comm' a', mul_comm' a']; exact mul_mono_left a' k)
theorem one_mul' (a : ℕ) : mul ONE a = a := by
  unfold mul ONE
  simp only [Nat.shiftRight_eq_div_pow]
  norm_num
  omega
theorem mul_one' (a : ℕ) : mul a ONE = a := by rw [mul_comm', one_mul']
theorem mul_le_left {a b : ℕ} (h : b ≤ ONE) : mul a b ≤ a := (mul_mono le_rfl h).trans_eq (mul_one' a)
theorem mul_le_right {a b : ℕ} (h : a ≤ ONE) : mul a b ≤ b := (mul_mono h le_rfl).trans_eq (one_mul' b)
theorem inv_le (k : ℕ) : INV k ≤ ONE := Nat.div_le_self _ _
theorem inv_half {k : ℕ} (h : 2 ≤ k) : INV k ≤ 2 ^ 126 := by
  have : 2 ≤ k.factorial := (Nat.factorial_le h).trans' (by decide)
  exact (Nat.div_le_div_left this (by decide)).trans (by decide)
theorem inv_zero : INV 0 = ONE := by decide
theorem inv_one : INV 1 = ONE := by decide

/-- The even and the odd sum after j turns of the series. -/
def ser (x2 n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (INV (2 * n), INV (2 * n + 1))
  | j + 1 => (INV (2 * (n - 1 - j)) + mul (ser x2 n j).1 x2, INV (2 * (n - 1 - j) + 1) + mul (ser x2 n j).2 x2)
theorem ser_eq (x2 n : ℕ) : ∀ j ≤ n, (List.range' (n - j) j).foldr
    (fun k y => (INV (2 * k) + mul y.1 x2, INV (2 * k + 1) + mul y.2 x2)) (INV (2 * n), INV (2 * n + 1)) = ser x2 n j
  | 0, _ => rfl
  | j + 1, h => by
    rw [List.range'_succ, List.foldr_cons, show n - (j + 1) + 1 = n - j by omega, ser_eq x2 n j (by omega), ser,
      show n - (j + 1) = n - 1 - j by omega]
theorem exp_eq (x s n : ℕ) : Exp x s n = ((fun p => mul p p)^[s] ((ser (mul x x) n n).1 + mul (ser (mul x x) n n).2 x),
    (fun p => mul p p)^[s] ((ser (mul x x) n n).1 - mul (ser (mul x x) n n).2 x)) := by
  have := ser_eq (mul x x) n n le_rfl
  rw [Nat.sub_self, ← List.range_eq_range'] at this
  simp only [Exp, this]
theorem ser_small {x2 n : ℕ} (h : x2 ≤ 2 ^ 125) : ∀ j, j < n ∨ j = 0 → (ser x2 n j).1 ≤ ONE ∧ (ser x2 n j).2 ≤ ONE
  | 0, _ => ⟨inv_le _, inv_le _⟩
  | j + 1, hj => by
    obtain ⟨a, b⟩ := ser_small (n := n) h j (.inl (by omega))
    have a' := mul_le_right (b := x2) a
    have b' := mul_le_right (b := x2) b
    have c := inv_half (k := 2 * (n - 1 - j)) (by omega)
    have d := inv_half (k := 2 * (n - 1 - j) + 1) (by omega)
    simp only [ser, ONE]; omega
/-- The last turn: the even sum lies from ONE to ONE + x2, and so does the odd sum. -/
theorem ser_last {x2 : ℕ} (h : x2 ≤ 2 ^ 125) (n : ℕ) : ONE ≤ (ser x2 n n).1 ∧ (ser x2 n n).1 ≤ ONE + x2 ∧
    ONE ≤ (ser x2 n n).2 ∧ (ser x2 n n).2 ≤ ONE + x2 := by
  cases n with
  | zero => simp only [ser, Nat.mul_zero, Nat.zero_add, inv_zero, inv_one]; omega
  | succ n =>
    obtain ⟨a, b⟩ := ser_small (n := n + 1) h n (.inl (by omega))
    have a' := mul_le_right (b := x2) a
    have b' := mul_le_right (b := x2) b
    simp only [ser, Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.zero_add, inv_zero, inv_one]; omega
theorem square_small {x : ℕ} (h : x ≤ 2 ^ 126) : mul x x ≤ 2 ^ 125 ∧ mul x x ≤ x :=
  ⟨(mul_mono h h).trans (by decide), mul_le_left (h.trans (by decide))⟩
/-- The two starts of the squarings. -/
theorem starts {x : ℕ} (h : x ≤ 2 ^ 126) (n : ℕ) : let e := (ser (mul x x) n n).1; let o := mul (ser (mul x x) n n).2 x
    ONE ≤ e ∧ o ≤ e ∧ e + o < 2 ^ 128 ∧ e - o ≤ ONE := by
  intro e o
  obtain ⟨s1, s2⟩ := square_small h
  obtain ⟨a, b, c, d⟩ := ser_last s1 n
  have lo : x ≤ o := (one_mul' x).ge.trans (mul_mono c le_rfl)
  have hi : o ≤ mul (ONE + 2 ^ 125) (2 ^ 126) := mul_mono (by omega) h
  have : mul (ONE + 2 ^ 125) (2 ^ 126) = 5 * 2 ^ 124 := by decide
  simp only [ONE] at *
  omega

/-! ## The series in real numbers -/
/-- The even sum (c = 0) and the odd sum (c = 1) after j turns, in real numbers. -/
def horner (X : ℝ) (n c : ℕ) : ℕ → ℝ
  | 0 => 1 / (2 * n + c)!
  | j + 1 => 1 / (2 * (n - 1 - j) + c)! + horner X n c j * X
theorem horner_eq (X : ℝ) (n c : ℕ) : ∀ j ≤ n, horner X n c j = ∑ i ∈ range (j + 1), X ^ i / (2 * (n - j + i) + c)!
  | 0, _ => by simp [horner]
  | j + 1, h => by
    rw [horner, horner_eq X n c j (by omega), sum_range_succ' _ (j + 1), sum_mul, add_comm, pow_zero, add_zero,
      show n - (j + 1) = n - 1 - j by omega]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show n - 1 - j + (i + 1) = n - j + i by omega]; ring
theorem sum_split (y : ℝ) : ∀ n : ℕ, ∑ m ∈ range (2 * n), y ^ m / m ! =
    ∑ i ∈ range n, (y ^ 2) ^ i / (2 * i + 0)! + (∑ i ∈ range n, (y ^ 2) ^ i / (2 * i + 1)!) * y
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_split y n, sum_range_succ, sum_range_succ, ← pow_mul,
      add_zero, pow_succ]
    ring
theorem series_eq (y : ℝ) (n : ℕ) :
    ∑ m ∈ range (2 * n + 2), y ^ m / m ! = horner (y ^ 2) n 0 n + horner (y ^ 2) n 1 n * y := by
  rw [horner_eq _ _ _ n le_rfl, horner_eq _ _ _ n le_rfl, show 2 * n + 2 = 2 * (n + 1) by ring, sum_split]
  simp only [Nat.sub_self, zero_add]
theorem inv_fact_mem (k : ℕ) : (0 : ℝ) ≤ 1 / k ! ∧ (1 : ℝ) / k ! ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast k.factorial_pos⟩
theorem horner_mem {X : ℝ} (h0 : 0 ≤ X) (h : X ≤ 1 / 64) (n c : ℕ) : ∀ j, 0 ≤ horner X n c j ∧ horner X n c j ≤ 2
  | 0 => ⟨(inv_fact_mem _).1, (inv_fact_mem _).2.trans one_le_two⟩
  | j + 1 => by
    obtain ⟨a, b⟩ := horner_mem h0 h n c j
    obtain ⟨d, e⟩ := inv_fact_mem (2 * (n - 1 - j) + c)
    rw [horner]
    exact ⟨by positivity, by nlinarith⟩

/-- The working value v lies under t by at most e units. -/
def Under (e : ℝ) (v : ℕ) (t : ℝ) : Prop := t - e / 2 ^ 127 ≤ v / 2 ^ 127 ∧ (v : ℝ) / 2 ^ 127 ≤ t
theorem under_inv (k : ℕ) : Under 1 (INV k) (1 / k !) := by
  have p : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have a : (INV k : ℝ) * k ! ≤ 2 ^ 127 := by exact_mod_cast Nat.div_mul_le_self ONE k !
  have b : (2 ^ 127 : ℝ) ≤ (INV k + 1) * k ! := by
    have := (Nat.lt_mul_div_succ ONE k.factorial_pos).le
    rw [mul_comm] at this
    exact_mod_cast this
  constructor
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ p (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) p]; linarith
theorem Under.mono {e e' t : ℝ} {v : ℕ} (h : Under e v t) (l : e ≤ e') : Under e' v t :=
  ⟨le_trans (by gcongr) h.1, h.2⟩
theorem Under.add {e e' s t : ℝ} {a b : ℕ} (h : Under e a s) (h' : Under e' b t) : Under (e + e') (a + b) (s + t) := by
  unfold Under at *
  push_cast
  rw [add_div, add_div]
  exact ⟨by linarith [h.1, h'.1], by linarith [h.2, h'.2]⟩
theorem Under.mul {e e' s t : ℝ} {a b : ℕ} (h : Under e a s) (h' : Under e' b t) (he : 0 ≤ e) (he' : 0 ≤ e') :
    Under (e * t + e' * s + 4) (mul a b) (s * t) := by
  have u := mul_le_real a b; have l := le_mul_real a b
  have a0 : (0 : ℝ) ≤ a / 2 ^ 127 := by positivity
  have b0 : (0 : ℝ) ≤ b / 2 ^ 127 := by positivity
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  refine ⟨?_, u.trans (mul_le_mul h2 h4 b0 (a0.trans h2))⟩
  have e4 : (e * t + e' * s + 4) / 2 ^ 127 = e / 2 ^ 127 * t + e' / 2 ^ 127 * s + 1 / 2 ^ 125 := by ring
  have p : 0 ≤ e' / 2 ^ 127 := by positivity
  rw [e4]
  generalize (a : ℝ) / 2 ^ 127 = α, (b : ℝ) / 2 ^ 127 = β, e / 2 ^ 127 = ε, e' / 2 ^ 127 = ε' at *
  nlinarith [mul_le_mul_of_nonneg_right h1 (b0.trans h4), mul_le_mul_of_nonneg_left h3 a0, mul_le_mul_of_nonneg_left h2 p]
theorem under_self (x : ℕ) : Under 0 x (x / 2 ^ 127) := ⟨by simp, le_rfl⟩

theorem ser_under {x2 : ℕ} {X : ℝ} (h : Under 4 x2 X) (h0 : 0 ≤ X) (h1 : X ≤ 1 / 64) (n : ℕ) :
    ∀ j, Under 26 (ser x2 n j).1 (horner X n 0 j) ∧ Under 26 (ser x2 n j).2 (horner X n 1 j)
  | 0 => ⟨(under_inv _).mono (by norm_num), (under_inv _).mono (by norm_num)⟩
  | j + 1 => by
    obtain ⟨a, b⟩ := ser_under h h0 h1 n j
    exact ⟨((under_inv _).add (a.mul h (by norm_num) (by norm_num))).mono (by linarith [(horner_mem h0 h1 n 0 j).2]),
      ((under_inv _).add (b.mul h (by norm_num) (by norm_num))).mono (by linarith [(horner_mem h0 h1 n 1 j).2])⟩

/-- The remainder of the series at arguments up to c. -/
def rest (c : ℝ) (n : ℕ) : ℝ := c ^ (2 * n + 2) * ((2 * n + 3) / ((2 * n + 2)! * (2 * n + 2)))
theorem exp_rest {y c : ℝ} (h : |y| ≤ c) (hc : c ≤ 1) (n : ℕ) :
    |Real.exp y - (horner (y ^ 2) n 0 n + horner (y ^ 2) n 1 n * y)| ≤ rest c n := by
  rw [← series_eq]
  refine (Real.exp_bound (h.trans hc) (n := 2 * n + 2) (by omega)).trans ?_
  unfold rest
  push_cast
  rw [show (2 * n + 2 + 1 : ℝ) = 2 * n + 3 by ring]
  gcongr
/-- The two starts of the squarings. -/
theorem starts_near {x : ℕ} {c : ℝ} (h : (x : ℝ) / 2 ^ 127 ≤ c) (hc : c ≤ 1 / 8) (n : ℕ) :
    let e := (ser (mul x x) n n).1; let o := mul (ser (mul x x) n n).2 x
    |((e + o : ℕ) : ℝ) / 2 ^ 127 - Real.exp (x / 2 ^ 127)| ≤ 1 / 2 ^ 121 + rest c n ∧
      |((e - o : ℕ) : ℝ) / 2 ^ 127 - Real.exp (-(x / 2 ^ 127))| ≤ 1 / 2 ^ 121 + rest c n := by
  dsimp only
  have x0 : (0 : ℝ) ≤ x / 2 ^ 127 := by positivity
  have hx : x ≤ 2 ^ 126 := by
    have : (x : ℝ) ≤ 2 ^ 126 := by rw [div_le_iff₀ (by positivity)] at h; nlinarith
    exact_mod_cast this
  have sq : Under 4 (mul x x) ((x / 2 ^ 127) ^ 2) := by
    simpa only [zero_mul, zero_add, add_zero, ← sq] using (under_self x).mul (under_self x) le_rfl le_rfl
  have X1 : ((x : ℝ) / 2 ^ 127) ^ 2 ≤ 1 / 64 := by nlinarith
  obtain ⟨a, b⟩ := ser_under sq (by positivity) X1 n n
  have d := (b.mul (under_self x) (by norm_num) le_rfl).mono (e' := 8) (by linarith)
  have up := exp_rest (y := x / 2 ^ 127) (c := c) (by rwa [abs_of_nonneg x0]) (by linarith) n
  have dn := exp_rest (y := -(x / 2 ^ 127)) (c := c) (by rwa [abs_neg, abs_of_nonneg x0]) (by linarith) n
  rw [neg_sq] at dn
  rw [Nat.cast_sub (starts hx n).2.1, Nat.cast_add, add_div, sub_div]
  obtain ⟨a1, a2⟩ := a; obtain ⟨d1, d2⟩ := d
  obtain ⟨u1, u2⟩ := abs_le.1 up; obtain ⟨n1, n2⟩ := abs_le.1 dn
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
end Ogive.Ints.Fx
