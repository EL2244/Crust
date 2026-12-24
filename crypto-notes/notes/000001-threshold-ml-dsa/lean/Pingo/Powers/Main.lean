import Pingo.Powers.Statement
import Pingo.Powers.Proof.Assemble
import Pingo.Powers.Proof.Figure
import Pingo.Powers.Proof.OnePool
import Pingo.Powers.Proof.Honest

/-! # Pingo with helpers ahead, the engine for the powers: the theorems -/
namespace Pingo.Powers

theorem realizes : Realizes := Proof.realizes
theorem hides : Hides := Proof.hides
theorem forwards : Forwards := Proof.forwards
theorem figure : Figure := Proof.figure
theorem errors : Errors := Proof.errorsClaim
theorem star : Star := Proof.starClaim
theorem points : Points := Proof.pointsClaim
theorem sums : Sums := Proof.sums
theorem pads : Pads := Proof.pads
theorem blinds : Blinds := Proof.blinds
theorem shows : Shows := Proof.shows
theorem keeps : Keeps := Proof.keeps
theorem lucky : Lucky := Proof.lucky
theorem roots : Roots := Proof.roots
theorem passes : Passes := Proof.passes

end Pingo.Powers
