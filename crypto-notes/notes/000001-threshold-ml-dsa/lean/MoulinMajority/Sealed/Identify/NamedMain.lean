import MoulinMajority.Sealed.Identify.Proof.AnyRun
import MoulinMajority.Sealed.Identify.Proof.Lined
import MoulinMajority.Sealed.Identify.Proof.Carry
/-! # The theorems on parties that a run left unnamed -/
namespace MoulinMajority.Sealed.Identify
theorem names_dropped : NamesDropped := Sure.namesDropped
theorem run_zero_free : RunZeroFree := Sure.runZeroFree
theorem late_in_run : LateInRun := Sure.lateInRun
theorem late_any_run : LateAnyRun := Sure.lateAnyRun
theorem timely_in_run : TimelyInRun := Sure.timelyInRun linedBelow carries
theorem late_in_run_alone : LateInRunAlone := Sure.lateInRunAlone late_in_run
theorem timely_in_run_alone : TimelyInRunAlone := Sure.timelyInRunAlone timely_in_run
end MoulinMajority.Sealed.Identify
