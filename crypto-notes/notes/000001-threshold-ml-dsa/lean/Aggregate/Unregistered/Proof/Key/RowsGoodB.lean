import Aggregate.Unregistered.Proof.Key.RowsDec

namespace Aggregate.Circuit.Unregistered.Rows

theorem good_v1 : allGood 280 23 (.val 1) = true := by decide +kernel
theorem good_v2 : allGood 280 23 (.val 2) = true := by decide +kernel

end Aggregate.Circuit.Unregistered.Rows
