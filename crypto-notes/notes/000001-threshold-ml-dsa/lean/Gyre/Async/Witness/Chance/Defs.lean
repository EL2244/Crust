import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Statement.Game.DigestMaps
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Rename
def Fixes {P A : Type} (σ : State P A) (g : Leaf P A → Leaf P A) : Prop :=
  ∀ s i H, Dealing.Dealt σ s i H → onHd g H = H
end Gyre.Async.Digests.Witness
