import Refine.PingoHelped.Proof.Low.Derive
import Refine.PingoHelped.Proof.Low.Seeds
import Refine.PingoHelped.Proof.Low.StepsFacts
import Refine.PingoHelped.Proof.Low.Score
import Refine.PingoHelped.Proof.Low.Claim
import Refine.PingoHelped.Proof.Low.Entries
import Refine.PingoHelped.Proof.Low.StepsProveSmall
/-! # The parts of pingo on the twenty rows -/
namespace Refine.PingoHelped
theorem numbers : Numbers := ⟨derives, tuned, seats, lengths, makes⟩
theorem proving : Proving := ⟨fills, fun hw => proves (Pingo.laws hw) hw⟩
end Refine.PingoHelped
