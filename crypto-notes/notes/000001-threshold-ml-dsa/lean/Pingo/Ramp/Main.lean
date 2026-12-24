import Pingo.Ramp.Statement
import Pingo.Ramp.Proof.Columns
import Pingo.Ramp.Proof.Written
import Pingo.Main
/-! # Pingo, dealt keys on a ramp and on a covering: the theorems -/
namespace Pingo.Ramp
theorem sameProblem : SameProblem := Proof.sameProblem
theorem normalForm' : NormalForm := Proof.normalForm'
theorem embeds : Embeds := Proof.embeds
theorem decides' : Decides := Proof.decides'
theorem columns : Columns := Proof.columns
theorem rests : Rests := Proof.rests
theorem checked : Checked := Proof.checked
theorem rampSigns : RampSigns := Proof.rampSigns
theorem wholeRamp : WholeRamp := Proof.wholeRamp_of wholeToKeyOnly
theorem checkedSized : CheckedSized := Proof.checkedSized_of sized Scores.printedHolds
theorem coverKey : CoverKey := Proof.coverKey
theorem listed : Listed := Proof.listed
theorem coverSigns : CoverSigns := Proof.coverSigns
theorem wholeCover : WholeCover := Proof.wholeCover_of wholeToKeyOnly
theorem coverSized : CoverSized := Proof.coverSized_of sized Scores.printedHolds
theorem checkedLooped : CheckedLooped := Proof.checkedLooped_of Contents.wholeLooped Scores.printedHolds
theorem checkedRated : CheckedRated := Proof.checkedRated_of checkedLooped
theorem coverLooped : CoverLooped := Proof.coverLooped_of Contents.wholeLooped Scores.printedHolds
end Pingo.Ramp
