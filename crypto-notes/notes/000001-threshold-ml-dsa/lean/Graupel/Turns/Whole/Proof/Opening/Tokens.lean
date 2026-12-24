import Graupel.Turns.Whole.Proof.Opening.Plan
import Graupel.Turns.Whole.Proof.TokenCarried
import Graupel.Turns.Whole.Proof.TokenRaised
/-! # Graupel with tokens, the count at the opening: the two steps of the layer toTokens -/
namespace Graupel.Proof.Sign.Tokens.Listed
theorem carried : Carried := fun _ _ B => carry_le (μ := id) (fun _ o _ => by cases o <;> rfl) B
theorem flagged : Raised := fun C E B _ => chance_le (fun o s h => by rw [wins, if_neg h]) B
end Graupel.Proof.Sign.Tokens.Listed
