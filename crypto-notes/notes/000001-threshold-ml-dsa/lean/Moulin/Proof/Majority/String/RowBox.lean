import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Check
import MoulinUnaided.Whole.Commit.Seed
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Layouts (Open Cnt via_calls)
open Moulin.Engine (Top Face Mid inTop)
open Moulin.Engine.Maj (Move Rules)
open MoulinUnaided.Whole.SeedLayer (lower)
open _root_.Common (onBelow)
open Moulin.Proof.Chain (spends_any)
variable {E : Moulin.Engine.Setup} {F : Face E} {α ι Y : Type} {o : F.Q → Bool} {n : ℕ}

def Boxes (F : Face E) (o : F.Q → Bool) : Prop :=
  ∀ (e : Moulin.Engine.Top F → Bool) n, (∀ y, ¬ o y → (e (.base y)).toNat ≤ n) → ∀ v x, Cnt e (inTop F (F.box v x)) n
theorem boxes (G : Box.Setup) (ι Y : Type) : Boxes (lower (CheckLayer.face G) ι Y) (Ask.isOra ·.1) := fun e n h v x => by
  rcases x with _ | _
  · exact ⟨h _ nofun, fun _ => trivial⟩
  · cases v
    exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
end MoulinUnaided.Whole.CheckKeys
