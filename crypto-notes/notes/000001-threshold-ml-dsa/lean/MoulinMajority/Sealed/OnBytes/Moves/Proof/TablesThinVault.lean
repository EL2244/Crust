import MoulinMajority.Sealed.OnBytes.Moves.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Moves.Proof.World
/-! # The type of the answers of the oracle and of the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev RealAns (G : Setup) : Oracle G ⊕ Kem G → Type := Two (Oracle.Ans G) Kem.Ans
end MoulinMajority.Sealed.OnBytes.Moves
