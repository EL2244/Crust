import RerandomisableKeys.TablesRules
/-! The total weight of the mask table, evaluated by the kernel. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Finset
/-- nxv with the operations written out -/
def fast (x v : ℕ) : ℕ :=
  let e := Nat.shiftRight (Nat.mul (Nat.mul 5 v) (Nat.add v (Nat.mul 16384 x))) 4
  let s (c y : ℕ) := Nat.sub c (Nat.shiftRight (Nat.mul y (Nat.mul 64 (Nat.mod e 67108864))) 32)
  let m (a b : ℕ) := cond (Nat.ble a b) a b
  m (Nat.add (Nat.shiftRight (Nat.shiftRight (s 2147483648 (s 1488522228 (s 515882323 (s 119192779 (s 20649271 (s 2851416 (s 316243 23239)))))))
    (m (Nat.shiftRight e 26) 31)) 13) 2) 262144
theorem fast_eq (x v) : fast x v = nxv x v := by
  have m : ∀ a b : ℕ, cond (Nat.ble a b) a b = min a b := fun a b => by
    rcases le_or_gt a b with h | h
    · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
    · rw [Bool.eq_false_iff.2 fun e => h.not_ge (Nat.le_of_ble_eq_true e), min_eq_right h.le]; rfl
  have s : ∀ a k : ℕ, Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow
  simp only [fast, m, s, nxv, ex2, coef, horner, zero_mul, Nat.zero_div, Nat.sub_zero]
  rfl
noncomputable def row (x n : ℕ) : ℕ := Nat.rec 0 (fun v s => Nat.add s (fast x v)) n
theorem row_eq (x n) : row x n = ∑ v ∈ range n, nxv x v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, ← fast_eq]; rfl
theorem rows : (List.range 32).map (row · 8192) = [2002044360, 1637128884, 1359071296, 1144783089, 977700911, 845868699, 740599224, 655536505, 585995914, 528497933, 480437353, 
    439847522, 405230972, 375437689, 349576413, 326950611, 307010919, 289320427, 273528469, 259351353, 246557563, 234957145, 
    224392266, 214731638, 205864853, 197698490, 190153286, 183161221, 176663898, 170610721, 164957884, 159667078] := by
  decide +kernel
theorem cell_sum : ∑ t ∈ range (2 ^ 18), cellWt t = 7305461159701519059 := by
  have : ∀ n, ∑ t ∈ range (n * 8192), cellWt t = ∑ x ∈ range n, mx x * row x 8192 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ _ n, row_eq n, mul_sum]
      refine congrArg _ (sum_congr rfl fun v m => ?_)
      have := mem_range.1 m
      rw [cellWt, show (n * 8192 + v) / 2 ^ 13 = n by omega, show (n * 8192 + v) % 2 ^ 13 = v by omega]
  rw [show 2 ^ 18 = 32 * 8192 by norm_num, this,
    sum_congr rfl (g := fun x => mx x * ((List.range 32).map (row · 8192)).getD x 0) fun x m => by simp [mem_range.1 m], rows]
  decide +kernel
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.cell_sum
