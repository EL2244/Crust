import Freshet.Dealing.Proof.Opened
import Freshet.Dealing.Witness.OpenedControl
/-! # Freshet: the bounds paid for opened sessions: the theorems

The first two theorems are on the views game (`Statement.Opened`), the next four on the preparation (`Dealing.Statement.Opened`), and the last three give figures
and controls. -/
namespace Freshet.Dealing.Opened

theorem renumbers : Views.Renumbers := Views.renumbers
theorem reducesMade : Views.ReducesMade := Views.reducesMade
theorem unforgeable : UnforgeableOpened := unforgeableOpened
theorem unnumberedUnforgeable : Unnumbered.UnforgeableOpened := Unnumbered.unforgeableOpened
theorem calls : OpenedCalls := openedCalls
theorem opensMet : OpensMet := Dealing.opensMet
theorem figures : Witness.OpenedFigures := Witness.openedFigures
theorem oneOpened : Witness.Coordinator.OneOpened := Witness.Coordinator.oneOpened
theorem atThreshold : Witness.Coordinator.AtThreshold := Witness.Coordinator.atThreshold

end Freshet.Dealing.Opened
