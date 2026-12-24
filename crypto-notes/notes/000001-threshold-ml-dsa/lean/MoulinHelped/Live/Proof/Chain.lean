import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
/-! # Liveness of helped Moulin: the payoff for events of the adversary's output

The simulation over the ideal signer is stated for the win of the game. Each of its steps but the last holds for any
payoff, and the last for each payoff that reads the adversary's output alone. `outLast E` is this payoff for an event
`E` of the output. Signs chains the steps (`chain_last`), and uses them with the event that no valid signature comes
out. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {α : Type}

def outLast (E : α → Prop) (a : α) (_ : State G) : Box.X Bool := pure (decide (E a))

end MoulinHelped.Live
