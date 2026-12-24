import Refine.MoulinMajorityFull.Proof.CoordinatorClaim
/-! # The tables and the account of the game beside the coordinator's code

Two readings serve the claims on the translated coordinator: the game's tables from the code's, and the game's account
from a result of its coordinator. The steps and the safe are layers of the game on bytes (Proof.ClaimFed).
Proof.LevelSpec states these claims. Its header and those of Proof.CoordinatorDrive and Main.Coordinator list what is
ideal, which plays do not count and what is left out. -/
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Setup}

def tabAns {Z : Type} {V : Z → Type} (t : (z : Z) → V z) : (z : Empty ⊕ Z) → Two Nothing V z
  | .inl e => e.elim
  | .inr z => t z
/-- The tables of the game on bytes, read from the code's: H, ExpandA and the tie weights for the steps, and the hash, G
and the PRF for the safe. The other layers have no oracle. -/
def tabOn (k : Kit G) {α : Type} (last : α → State G → Box.X Bool) (X : Tables) : (z : (onBytes k last).Z) → (onBytes k last).V z
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl e)) => e.elim
  | .inl (.inr (.inr z)) => X.ora z
  | .inr (.inl f) => X.fn f
  | .inr (.inr e) => e.elim
/-- The account that a result of the game's coordinator gives: the key, the selector, the failed sets with their findings,
the parties that missed a deadline, and the run identifiers of the batches. -/
def acct (y : Played G × ByteBlame.CoordRuns G) : Account G := ((y.1.1, y.1.2.1, y.1.2.2.1, y.2.2), y.1.2.2.2)

end Refine.MoulinMajorityFull.Coordinator
