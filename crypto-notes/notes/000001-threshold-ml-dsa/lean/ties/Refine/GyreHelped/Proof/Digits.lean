import Rust.Std.Bytes
import Mathlib.Data.Nat.Digits.Lemmas
/-! # Windows of bits and digits of a number -/
namespace Refine.GyreHelped
open Rust Common

/-- The bits of `T` from place `a` to place `b`. -/
def window (T a b : ℕ) : ℕ := T % 2 ^ b / 2 ^ a

theorem window_lt (T : ℕ) {a b : ℕ} (h : a ≤ b) : window T a b < 2 ^ (b - a) := by
  rw [window, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel h]
  exact Nat.mod_lt _ (by positivity)
theorem window_grow (T : ℕ) {a b : ℕ} (w : ℕ) (h : a ≤ b) : window T a (b + w) = window T a b + T / 2 ^ b % 2 ^ w * 2 ^ (b - a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [window, window, pow_add, Nat.mod_mul, Nat.add_sub_cancel_left, pow_add 2 a c, mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity), mul_comm (2 ^ c)]
theorem window_low (T : ℕ) {a b w : ℕ} (h : a + w ≤ b) : window T a b % 2 ^ w = T / 2 ^ a % 2 ^ w := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [window, add_assoc, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
theorem window_high (T a b w : ℕ) : window T a b / 2 ^ w = window T (a + w) b := by
  rw [window, window, Nat.div_div_eq_div_mul, pow_add]
theorem window_self (T a : ℕ) : window T a a = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
theorem or_shift {x y s : ℕ} (h : x < 2 ^ s) : x ||| y * 2 ^ s = x + y * 2 ^ s := by
  rw [Nat.or_comm, mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, add_comm]

theorem digit_ofDigits {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) {k : ℕ} (hk : k < l.length) : Nat.ofDigits B l / B ^ k % B = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    have ha := h a (by simp)
    rw [Nat.ofDigits_cons]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
      exact ih (fun x hx => h x (by simp [hx])) (by simpa using hk)
theorem ofDigits_lt {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) : Nat.ofDigits B l < B ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    nlinarith
theorem ofDigits_digits (B n T : ℕ) : Nat.ofDigits B ((List.range n).map fun i => T / B ^ i % B) = T % B ^ n := by
  induction n generalizing T with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons, pow_succ', Nat.mod_mul, ← ih]
    simp [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, zero_add, ih]
    congr 1
    exact Fin.ext (by simp)
theorem byte_number (x : Bytes) {k : ℕ} (hk : k < x.length) : number x / 2 ^ (8 * k) % 2 ^ 8 = x[k].val := by
  have := digit_ofDigits (B := 256) (l := x.map Fin.val) (by simp) (k := k) (by simpa using hk)
  rw [pow_mul]
  simpa [number] using this
theorem le_concat (n k : ℕ) : le (n + 1) k = le n k ++ [Fin.ofNat 256 (k / 256 ^ n)] := by simp [le, List.range_succ]
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  rw [← number_le]
  simpa using le_number (le n k)
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← number_le, h, number_le, Nat.mod_eq_of_lt hb]
end Refine.GyreHelped
