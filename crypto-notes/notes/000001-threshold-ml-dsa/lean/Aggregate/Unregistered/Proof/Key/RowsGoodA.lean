import Aggregate.Unregistered.Proof.Key.RowsDec

namespace Aggregate.Circuit.Unregistered.Rows

theorem good_p1 : allGood 280 8 .p1 = true := by decide +kernel
theorem good_p2 : allGood 280 8 .p2 = true := by decide +kernel
theorem good_p3 : allGood 280 4 .p3 = true := by decide +kernel
theorem good_p4 : allGood 280 2 .p4 = true := by decide +kernel
theorem good_cnt : allGood 5 280 .cnt = true := by decide +kernel
theorem good_high : good .high = true := by decide +kernel
theorem good_tk : allGood 4 280 .tk = true := by decide +kernel
theorem good_tk4 : allGood 1 256 (fun _ => .tk 4) = true := by decide +kernel
theorem draw_free : ∀ i < 105, workB (streamWord i) = false := by decide +kernel

end Aggregate.Circuit.Unregistered.Rows
