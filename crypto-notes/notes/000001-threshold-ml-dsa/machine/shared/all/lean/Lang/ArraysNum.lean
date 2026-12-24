import Lang.ArraysMore
import Calls.Num
/-! Arrays against the sums and little-endian numbers of the numeric routines. -/
namespace Threshold.Lang
open Threshold.Num
variable {a : Vec} {b c : List Nat} {o p n m L : Nat}

theorem sumN_succ (f : Nat → Nat) : sumN (n + 1) f = sumN n f + f n := rfl
theorem sumN_same {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumN_succ, ih fun k hk => h k (by omega), h n (by omega)]
theorem sumN_split (f : Nat → Nat) : sumN (n + m) f = sumN n f + sumN m fun k => f (n + k) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, sumN_succ, sumN_succ, ih, Nat.add_assoc]
theorem sumN_bound {f : Nat → Nat} (h : ∀ k, k < n → f k ≤ L) : sumN n f ≤ n * L := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN_succ, Nat.succ_mul]; exact Nat.add_le_add (ih fun k hk => h k (by omega)) (h n (by omega))
theorem sumN_zero {f : Nat → Nat} (h : ∀ k, k < n → f k = 0) : sumN n f = 0 :=
  Nat.le_zero.mp (by simpa using sumN_bound (L := 0) fun k hk => Nat.le_of_eq (h k hk))
theorem le_step : le b o (n + 1) = le b o n + b.getD (o + n) 0 * 256 ^ n := rfl
theorem le_same (h : ∀ k, k < n → b.getD (o + k) 0 = c.getD (p + k) 0) : le b o n = le c p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [le_step, le_step, ih fun k hk => h k (by omega), h n (by omega)]
theorem le_slice (h : p + m ≤ n) : le (slice a o n).toList p m = le a.toList (o + p) m :=
  le_same fun k hk => by rw [getD_toList, getD_toList, rd_slice_lt (by omega), Nat.add_assoc]
theorem le_slice_zero (h : m ≤ n) : le (slice a o n).toList 0 m = le a.toList o m := le_slice (by omega)
theorem le_split : le b o (n + m) = le b o n + le b (o + n) m * 256 ^ n := by
  induction m with
  | zero => simp [le]
  | succ m ih =>
    rw [← Nat.add_assoc, le_step, le_step, ih, Nat.add_mul, Nat.add_assoc o, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm m, Nat.add_assoc]
theorem le_below (h : Bnd a 256) : le a.toList o n < 256 ^ n := by
  induction n with
  | zero => simp [le]
  | succ n ih =>
    have h1 : rd a (o + n) * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := h (o + n); omega)
    rw [le_step, getD_toList, Nat.pow_succ]; omega
theorem le_two : le a.toList o 2 = rd a o + rd a (o + 1) * 2 ^ 8 := by simp [le, rd_eq]
theorem le_four : le a.toList o 4 = rd a o + rd a (o + 1) * 2 ^ 8 + rd a (o + 2) * 2 ^ 16 + rd a (o + 3) * 2 ^ 24 := by
  simp [le, rd_eq]
theorem le_eight : le b o 8 = le b o 4 + le b (o + 4) 4 * 2 ^ 32 := le_split (n := 4) (m := 4)
/-- Reading from a part of a stream. -/
theorem le_take (h : o + m ≤ n) : le (b.take n) o m = le b o m :=
  le_same fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show o + k < n by omega)]
theorem le_drop : le (b.drop p) o m = le b (p + o) m :=
  le_same fun k _ => by simp [List.getD_eq_getElem?_getD, Nat.add_assoc]

end Threshold.Lang
