import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Shared.RowKeep
import MoulinUnaided.Proof.Shared.RowSpec
open MoulinUnaided.Box MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply Values Unset Strings Sparse naming)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (lasts)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (k : Kit G)
abbrev acts (G : Box.Setup) := marks (F := ProtocolLayer.face G) Join.Ask.isOra
abbrev moves := Move.isOra (hubs G k.D)

theorem counts : Counts := fun _ _ _ _ _ =>
  ⟨fun y => by
    cases y with
    | other e => exact e.elim
    | _ => exact ⟨⟨le_rfl, fun _ => trivial⟩, one_le_two, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem leads_coins [coins : Fact CrsLayer.Passing] (j) : Hop.ShapedAbove (toCoins (α := α) k) (acts G) (moves k) points Sparse (max · 1) 1 5 j False :=
  Rows.leads_plain _ _ _ _ _ coins.out j

end MoulinUnaided.Whole.Parts.Solvers
