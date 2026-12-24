import Refine.MoulinSealedBound.Moves.Filed.Controls
import Refine.MoulinSealedBound.Moves.Filed.Runs
/-! # The theorems on the caller that reads key files, in front of the code -/
namespace Refine.MoulinSealedBound.Moves.Filed
theorem transfer_free : Transfer := transfer_holds
theorem caller_lifts : Lifts := lifts
theorem caller_counts : Counts := counts
theorem trust_derived : Derives := derives
theorem caller_bounded : Bounded := bounded
theorem gains_apply : Applies := applies
theorem met : Met := met_holds
theorem caller_tests : Tests := tests
theorem caller_tells : Tells := tells
theorem confirms : Confirms := confirms_holds
theorem file_opens : FileOpens := file_opens_holds
theorem passes : Passes := passes_holds
end Refine.MoulinSealedBound.Moves.Filed
