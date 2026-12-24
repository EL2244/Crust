import Aggregate.Unregistered.Proof.Key.RowsDec

namespace Aggregate.Circuit.Unregistered.Rows

theorem good_v5 : allGood 256 23 (.val 5) = true := by decide +kernel

end Aggregate.Circuit.Unregistered.Rows
