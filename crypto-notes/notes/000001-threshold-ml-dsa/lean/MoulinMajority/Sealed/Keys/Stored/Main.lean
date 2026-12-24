import MoulinMajority.Sealed.Keys.Stored.Swaps
import MoulinMajority.Sealed.Keys.Stored.MoreProof
import MoulinMajority.Sealed.Keys.Stored.Figures
/-! # The theorems on stored shares for key runs under the sealed layer -/
namespace MoulinMajority.Sealed.Keys.Stored
theorem consistent : Consistent := consistent_holds
theorem consistent_quantum : ConsistentQuantum := consistentQuantum
theorem consistent_borne : ConsistentBorne := consistentBorne
theorem kept_is_stored : KeptIsStored := keptIsStored
theorem figures : ConsistentFigures := consistentFigures
theorem bends : Bends := Keys.bends
theorem tears : Tears := Keys.tears
theorem one_key : OneKey := oneKey
theorem swaps : Swaps := Keys.swaps
theorem joint : Joint := joint_holds
theorem uncapped : Uncapped := Keys.uncapped
theorem more_figures : MoreFigures := moreFigures
theorem grows : Grows := grows_holds
theorem paired : Paired := Keys.paired
theorem key_stays : KeyStays := keyStays
theorem later : Later := Keys.later
end MoulinMajority.Sealed.Keys.Stored
