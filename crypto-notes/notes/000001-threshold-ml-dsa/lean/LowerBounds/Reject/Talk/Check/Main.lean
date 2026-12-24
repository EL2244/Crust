import LowerBounds.Reject.Talk.Check.Proof.Bound
import LowerBounds.Reject.Talk.Check.Proof.Local
/-! # A check on the responses: the theorems -/
namespace LowerBounds.Reject.Talk.Check

/-- A plain protocol followed by a measurable check on the responses alone obeys the bounds for plain protocols. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- With such a check one attempt still passes with chance at most 1/66, 1/1,500 and 1/60,000 at 9, 13 and 17 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

/-- Local tests obey their bound when a measurable check on the responses follows. -/
theorem localTests : LocalTests := localTests_holds

/-- If the proof covers each passing transcript, any further event keeps the bound. -/
theorem shownFirst : ShownFirst := shownFirst_holds

/-- A proof for the protocol serves after the check, at the error times the ratio of the pass rates. -/
theorem transfer : Transfer := transfer_holds

end LowerBounds.Reject.Talk.Check
