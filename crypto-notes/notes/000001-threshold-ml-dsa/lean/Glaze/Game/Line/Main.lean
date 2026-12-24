import Glaze.Game.Proof.Line.All
/-! # Glaze: the heavy draws as programs that count steps -/
namespace Glaze.Game.Line.Main

theorem programs : Programs := Line.programs law made
theorem closes : Closes := Line.closes programs
theorem occur : Occur := Line.occur
theorem inputFits : InputFits := Line.inputFits
theorem copied : Copied := Line.copied
theorem failingFails : FailingFails := Line.failingFails

end Glaze.Game.Line.Main
