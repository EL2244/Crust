import MoulinMajority.Sealed.Identify.Proof.CheckedTop
import MoulinMajority.Sealed.Identify.Proof.CheckedHelps
import MoulinMajority.Sealed.Identify.Proof.CheckedLog
/-! # The theorems on checked batches -/
namespace MoulinMajority.Sealed.Identify
theorem batch_checked : BatchChecked := Check.batchChecked_of Check.checkedBelow fun hG h => h.helps hG
theorem batch_checked_classical : BatchCheckedClassical := Check.checkedClassical batch_checked
theorem batch_checked_quantum : BatchCheckedQuantum := Check.checkedQuantum batch_checked
theorem ends_checked : EndsChecked := Check.endsChecked_of batch_checked Sure.logHelped
theorem ends_checked_alone : EndsCheckedAlone := Check.checkedAlone ends_checked
end MoulinMajority.Sealed.Identify
