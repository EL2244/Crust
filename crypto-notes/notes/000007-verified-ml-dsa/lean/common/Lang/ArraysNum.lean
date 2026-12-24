import Lang.ArraysMore
import Basic.Bytes
/-! Arrays against the sums and little-endian numbers of the numeric routines. -/
namespace MlDsa.Lang
open MlDsa.Num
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
theorem le_four : le a.toList o 4 = rd a o + rd a (o + 1) * 2 ^ 8 + rd a (o + 2) * 2 ^ 16 + rd a (o + 3) * 2 ^ 24 := by
  simp [le, rd_eq]
theorem le_eight : le b o 8 = le b o 4 + le b (o + 4) 4 * 2 ^ 32 := le_split (n := 4) (m := 4)
end MlDsa.Lang
