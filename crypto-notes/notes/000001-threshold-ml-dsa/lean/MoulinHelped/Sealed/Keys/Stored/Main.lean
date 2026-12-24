import MoulinHelped.Sealed.Keys.Stored.Swaps
import MoulinHelped.Sealed.Keys.Stored.MoreProof
import MoulinHelped.Sealed.Keys.Stored.Figures
/-! # The theorems on stored shares for key runs under the sealed layer -/
namespace MoulinHelped.Sealed.Keys.Stored
theorem consistent : Consistent := consistent_holds
theorem consistent_quantum : ConsistentQuantum := consistentQuantum
theorem consistent_borne : ConsistentBorne := consistentBorne
theorem kept_is_stored : KeptIsStored := keptIsStored
theorem figures : ConsistentFigures := consistentFigures
theorem bends : Bends := Keys.bends
theorem tears : Tears := Keys.tears
theorem same_key : SameKey := sameKey
theorem swaps : Swaps := Keys.swaps
theorem joint : Joint := joint_holds
theorem uncapped : Uncapped := Keys.uncapped
theorem no_cap : NoCap := noCap
theorem more_figures : MoreFigures := moreFigures
theorem grows : Grows := grows_holds
theorem paired : Paired := Keys.paired
theorem key_stays : KeyStays := keyStays
theorem later : Later := Keys.later
end MoulinHelped.Sealed.Keys.Stored
