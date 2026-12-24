import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Commit.Scheme
import MoulinUnaided.Whole.Pairwise.Prf
open MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Called
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Engine
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends onBelow)
open Moulin.Proof.Chain (toOne toCore toSis)
open Moulin.Proof.Box (X)
variable {α β : Type}
attribute [local irreducible] crs trapdoor MoulinUnaided.Whole.LatticeCommit.comKeys layoutOf placing

theorem via_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) : (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => exact (Hop.via_bind g (h x) _).trans (congrArg _ (funext ih))
theorem serve_via {Q Q' Q'' σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q) → Prog Q' R' (R x))
    (h : (y : Q') → σ → Prog Q'' R'' (R' y × σ)) (p : Prog Q R β) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
end Moulin.Proof.Called
