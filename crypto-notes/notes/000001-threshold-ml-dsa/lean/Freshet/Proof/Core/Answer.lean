import Freshet.Proof.Core.Guess.Guess
/-! # Consent at the answer

`BoundAnswer` follows from the split, the chain for no reused binding, the bounds on the bad states, and the bound for
each guessed slot. -/
noncomputable section
namespace Freshet.Core.Games

/-- The bound for a win that reuses slot `n`'s unanswered binding. -/
theorem guessBound : GuessBound := Guess.guessBound_of badDBound badBBound

/-- **Consent at the answer.** -/
theorem boundAnswer : BoundAnswer := boundAnswer_of_guess guessBound
end Freshet.Core.Games
