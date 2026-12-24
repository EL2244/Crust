import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
/-! # Graupel's reductions: the pieces of the coin

The coin of a batch is read from an oracle at a string that ends with the pieces of all signers. The layers `control`
and `toHanded` form that string with the function here. -/
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Common (Layer Nothing)
open Graupel.Proof.Sign (Engine Top Caps Output)

/-- The digests `y k` of the listed parties, joined as one string in the order of the list. -/
def joined (l : List Party) (y : Party → Dig) : Bytes := l.flatMap fun k => List.ofFn (y k)
end Graupel.Proof.Up
