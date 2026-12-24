import Aggregate.Unregistered.Proof.Key.RowsDec

namespace Aggregate.Circuit.Unregistered.Rows

theorem good_v3 : allGood 280 23 (.val 3) = true := by decide +kernel
theorem good_v4 : allGood 272 23 (.val 4) = true := by decide +kernel

end Aggregate.Circuit.Unregistered.Rows
