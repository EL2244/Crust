import Refine.RimeEarned.Proof.Base
/-! # Bounds in fixed point -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
namespace Fx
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
theorem le_mul_left {a b : ℕ} (h : ONE ≤ b) : a ≤ mul a b := (mul_one' a).ge.trans (mul_mono le_rfl h)
theorem one_lt : ONE < 2 ^ 128 := by decide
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
theorem exp_eq (x s n : ℕ) : exp x s n = ((fun p => mul p p)^[s] ((ser (mul x x) n n).1 + mul (ser (mul x x) n n).2 x),
    (fun p => mul p p)^[s] ((ser (mul x x) n n).1 - mul (ser (mul x x) n n).2 x)) := by
  have := ser_eq (mul x x) n n le_rfl
  rw [Nat.sub_self, ← List.range_eq_range'] at this
  simp only [exp, this]
theorem ser_mono {x x' : ℕ} (h : x ≤ x') (n : ℕ) : ∀ j, (ser x n j).1 ≤ (ser x' n j).1 ∧ (ser x n j).2 ≤ (ser x' n j).2
  | 0 => ⟨le_rfl, le_rfl⟩
  | j + 1 => ⟨Nat.add_le_add_left (mul_mono (ser_mono h n j).1 h) _, Nat.add_le_add_left (mul_mono (ser_mono h n j).2 h) _⟩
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
theorem iter_mono {a b : ℕ} (h : a ≤ b) : ∀ s, (fun p => mul p p)^[s] a ≤ (fun p => mul p p)^[s] b
  | 0 => h
  | s + 1 => by simp only [Function.iterate_succ_apply']; exact mul_mono (iter_mono h s) (iter_mono h s)
theorem iter_down {a : ℕ} (h : a ≤ ONE) : ∀ s, (fun p => mul p p)^[s] a ≤ ONE
  | 0 => h
  | s + 1 => by simp only [Function.iterate_succ_apply']; exact (mul_le_left (iter_down h s)).trans (iter_down h s)
theorem iter_up {a : ℕ} (h : ONE ≤ a) : ∀ s, ONE ≤ (fun p => mul p p)^[s] a
  | 0 => h
  | s + 1 => by simp only [Function.iterate_succ_apply']; exact (iter_up h s).trans (le_mul_left (iter_up h s))
theorem iter_grows {a : ℕ} (h : ONE ≤ a) {j s : ℕ} (hj : j ≤ s) : (fun p => mul p p)^[j] a ≤ (fun p => mul p p)^[s] a := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih => simp only [Function.iterate_succ_apply']; exact ih.trans (le_mul_left (iter_up h _))
theorem exp_down_le {x : ℕ} (h : x ≤ 2 ^ 126) (s n : ℕ) : (exp x s n).2 ≤ ONE := by
  rw [exp_eq]; exact iter_down (starts h n).2.2.2 s
theorem exp_up_ge {x : ℕ} (h : x ≤ 2 ^ 126) (s n : ℕ) : ONE ≤ (exp x s n).1 := by
  rw [exp_eq]; exact iter_up ((starts h n).1.trans (Nat.le_add_right _ _)) s
theorem exp_up_mono {x x' : ℕ} (h : x ≤ x') (s n : ℕ) : (exp x s n).1 ≤ (exp x' s n).1 := by
  rw [exp_eq, exp_eq]
  obtain ⟨a, b⟩ := ser_mono (mul_mono h h) n n
  exact iter_mono (Nat.add_le_add a (mul_mono b h)) s
end Fx
end Refine.RimeEarned
