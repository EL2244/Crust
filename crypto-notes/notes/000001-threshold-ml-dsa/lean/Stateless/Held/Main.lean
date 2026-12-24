import Stateless.Held.Proof.Real
import Stateless.Held.Proof.Places
import Stateless.Held.Proof.Ends
import Stateless.Steps.Main
/-! # Shares, the masks at their own distribution, solvers and figures: the theorems -/
namespace Stateless.Held

theorem readsHeld' : ReadsHeld := readsHeld
theorem playable' : Playable := playable
theorem masksOwn' : MasksOwn := fun P H expandA J N c n L B hB hL =>
  Listed.bound_eq .. ▸ Steps.unique65' P H expandA J N c n L B hB hL
theorem labelsOwn' : LabelsOwn := fun P H expandA J m c n L B hB hL =>
  Listed.bound_eq .. ▸ Steps.uniqueLabels65' P H expandA J m c n L B hB hL
theorem byPlace' : ByPlace := byPlace_of Steps.unique65' Steps.uniqueLabels65' Steps.uniqueAll65'
theorem standardKey' : StandardKey := standardKey_of Steps.unique65'
theorem figures' : Figures := figures
end Stateless.Held
