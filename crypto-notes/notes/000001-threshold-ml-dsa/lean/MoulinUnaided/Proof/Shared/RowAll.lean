import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.TopSecret
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeAdds
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Crs
import MoulinUnaided.Whole.Pairwise.Prf
open Shared.Gauss Moulin.Proof MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply naming)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (lasts)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (tally)
variable {G : Box.Setup} {α : Type} {last : α → State G → Box.X Bool}
section
variable (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
variable [Fact CrsLayer.Passing]
omit hl
omit [Fact CrsLayer.Passing] in
theorem quiet {ι Y : Type} (ring μ) (r) (B : Caller G ι Y Leak) : selfTarget
    ((Chain.toSis G.caps).run ((Chain.toCore G.caps).run ((Chain.toOne G.caps r).run ((own ring μ Sim.leak).run B)))) = 0 :=
  Chain.silent _ r _ (Chain.leaves_run _ (P := fun _ => True) (fun _ => Hop.leaves_true _) fun o z _ =>
    Core.leaves_via _ (by
      cases o with
      | modP no x => rfl
      | modQ no y => simp only [Sim.leak]; cases z.2.2.2.2.2.s.stored[no]?; exacts [rfl, fun _ => rfl]))
end
end MoulinUnaided.Whole.Parts.Solvers
