import Refine.PingoHelped.Proof.Honest.Pool
import Refine.PingoHelped.Proof.Honest.Commit
import Refine.PingoHelped.Proof.Honest.Reveal
import Refine.PingoHelped.Proof.Honest.Answer
import Refine.PingoHelped.Proof.Honest.Prove
import Refine.PingoHelped.Proof.Honest.Crewed
/-! # The top on honest replies -/
namespace Refine.PingoHelped
theorem honest : NamesPass ∧ TossPasses ∧ CommitsOpen ∧ RevealsPass ∧ Unpads ∧ ProofsPass ∧ Unlocks ∧ Crewed ∧ OutsideReplies ∧
    OnList :=
  ⟨namesPass, tossPasses, commitsOpen, revealsPass, unpads, proofsPass, unlocks, crewed, outsideReplies, onList⟩
end Refine.PingoHelped
