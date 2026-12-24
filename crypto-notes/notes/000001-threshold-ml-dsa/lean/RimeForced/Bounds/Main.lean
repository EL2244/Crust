import RimeForced.Bounds.Proof.Sets
import RimeForced.Bounds.Proof.Hidden
import RimeForced.Bounds.Proof.Masks
/-! # Forced draws, what no such form names: the theorems -/
namespace RimeForced.Bounds.Main

theorem oneSetEach : OneSetEach := Bounds.oneSetEach
theorem uniformDraws : UniformDraws := Bounds.uniformDraws
theorem knownCheaters : KnownCheaters := Bounds.knownCheaters
theorem hiddenCheaters : HiddenCheaters := Bounds.hiddenCheaters
theorem oneRefuserEach : OneRefuserEach := Bounds.oneRefuserEach
theorem figures : Figures := Bounds.figures
theorem masksGivePairs : MasksGivePairs := Bounds.masksGivePairs

end RimeForced.Bounds.Main
