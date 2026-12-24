import CallerProg.BaseSpec
/-! Replies that are filled from the left, and bounds on numbers that are read. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical

theorem four {a : Vec} {o n : Nat} (h : n < 256 ^ (slice a o 4).size) : n < 2 ^ 32 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 256) (by decide) size_slice_le)
theorem all_take {a : Vec} {n : Nat} (h : a.size = n) : a.toList = a.toList.take n := (List.take_of_length_le (by simp [h])).symm
theorem take_put {a b : Vec} {n k : Nat} (hk : k = n + b.size) (h : k ≤ a.size) : (splice a n b).toList.take k = a.toList.take n ++ b.toList :=
  hk ▸ take_splice_all (hk ▸ h) rfl
theorem toList_first {a : Vec} {n v : Nat} (h : a.size = n + 1) : (wr a 0 v).toList = v :: (slice a 1 n).toList := by
  rw [toList_cons (n := n) (by simpa), rd_wr_same (by omega), slice_wr_out (by omega)]
theorem eight {a : Vec} {o n : Nat} (h : n < 256 ^ (slice a o 8).size) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 256) (by decide) size_slice_le)
end Threshold.CCode
