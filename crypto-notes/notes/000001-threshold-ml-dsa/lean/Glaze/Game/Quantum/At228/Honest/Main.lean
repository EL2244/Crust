import Glaze.Game.Proof.Honest.Caught
import Glaze.Game.Quantum.At228.Proof.Honest.WholeFlag
import Glaze.Game.Quantum.At228.Proof.Honest.Stuck
import Glaze.Game.Proof.Honest.Passing
import Glaze.Game.Quantum.At228.Proof.Honest.Whole
import Glaze.Game.Proof.Honest.Printed
import Glaze.Game.Honest.Main
/-! # Glaze: the honest run -/
namespace Glaze.Game.At228.Honest

theorem runs₃ : Runs₃ := Run.runs₃
theorem signs₃ : Signs₃ := Run.signs₃
theorem correct₃ : Correct₃ := Run.correct₃
theorem anyReplies : AnyReplies := Run.anyReplies

end Glaze.Game.At228.Honest
