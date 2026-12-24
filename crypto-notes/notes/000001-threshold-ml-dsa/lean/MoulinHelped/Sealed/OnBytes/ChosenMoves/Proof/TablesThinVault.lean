import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.World
/-! # The type of the answers of the oracle and of the KEM -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev RealAns (G : Setup) : Oracle G ⊕ Kem G → Type := Two (Oracle.Ans G) Kem.Ans
end MoulinHelped.Sealed.OnBytes.ChosenMoves
