import Common.Hops.Statement.Boxes
import ShortLived.Proof.SealedSeeds
import Ml87.ShortLived.Proof.SealedPlain
-- A copy of `ShortLived.Proof.SealedCheck` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The oracles below the box of hidden openings -/
noncomputable section
namespace ShortLived.Sealed
open Common Common.Hop Classical Function
open scoped ENNReal
variable {St Sd D W : Type} {Pd : St → Type}

/-- The value of the oracle under a label. -/
abbrev Pair (D : Type) (Pd : St → Type) : St → Type := fun x => D × Pd x
abbrev Below (Sd D : Type) (Pd : St → Type) := Hide.Call.Reply (Shown.Msg.Reply Sd (Pair D Pd)) (Shown.Ans Sd (Pair D Pd))
variable [∀ x, AddCommGroup (Pd x)]
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] (m : ℕ)

/-- The digest of a value. -/
def digestOf (p : St × Sd) (v : Shown.Ans Sd (Pair D Pd) p) : D := v.1
end ShortLived.Sealed
