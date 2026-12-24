import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.NodesKeep
import Common.Hops.Proof.HiddenLate
import MoulinMajority.Proof.LinkGuessBase
/-! # No ciphertext is taken before it is made -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Linking.Guess
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

def Fresh (s : Mid G) (T : Tab (Below G)) : Prop := ∀ i u t j, s.sends.lookup (i, u, t, j) = none → T (.inl (.inr (.sent i u t j))) = none
def sends : Svc G → Bool := (· matches .wish _ (.send ..))
def takes : Svc G → Bool := (· matches .wish _ (.cts _))
end Log
end MoulinHelped.Sealed.OnBytes.ChosenMoves
