import RimeWider.Proof.Groups
import RimeWider.Proof.Hidden
import RimeWider.Proof.Family
import RimeWider.Proof.Ramp
import RimeWider.Proof.Rests
/-! # Local rejection for larger groups: the lemmas on what the estimates show -/
namespace RimeWider

theorem groupPosterior : GroupPosterior := Proof.groupPosterior
theorem rampHidden : RampHidden := Proof.rampHidden
theorem hiddenSumAny : HiddenSum := Proof.hiddenSumAny
theorem rampSum : RampSum := Proof.rampSum
theorem rests : Rests := Proof.rests

end RimeWider
