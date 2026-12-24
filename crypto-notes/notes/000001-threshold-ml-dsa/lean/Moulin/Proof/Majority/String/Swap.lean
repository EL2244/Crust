import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Majority.Link.Lazy
import MoulinUnaided.Whole.Commit.Seed
open _root_.Common Shared.Gauss Moulin.Engine Moulin.Engine.Maj
noncomputable section
namespace MoulinUnaided.Whole.SeedLayer
namespace Swap
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazy_bind)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' val_ret val_pure val_map val_project val_aside)
variable {G : Setup} {F : Face G} {α β κ : Type}
  (K : Taking F α)
attribute [local irreducible] Maj.answer paired

abbrev Side (F : Face G) := lower F (LatticeCommit.ComKeys G) Unit
def hostK (x : Moulin.Engine.Top (Side F)) (z : K.σ × Tab K.V) : PMF (x.Reply (Side F) × K.σ × Tab K.V) :=
  (lazyT K.ν (K.around x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_hostK (p : Prog (Moulin.Engine.Top (Side F)) (Top.Reply (Side F)) β) (g : β → K.σ × Tab K.V → ℝ≥0∞) (w T) :
    val (hostK K) g p (w, T) = avg (lazyT K.ν (p.serve K.around w) T) fun r => g r.1.1 (r.1.2, r.2) := by
  induction p generalizing w T with
  | ret a => exact (val_ret ..).trans (avg_pure ((a, w), T) fun r : (β × K.σ) × _ => g r.1.1 (r.1.2, r.2)).symm
  | draw p k ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b w T)).trans (avg_bind' ..).symm)
  | ask x k ih =>
    refine (Tool.Hyb.val_ask ..).trans ((avg_map ..).trans (Eq.trans ?_ (congrArg (avg · _) (lazyT_bind _ _ _)).symm))
    exact (congrArg _ (funext fun r => ih _ _ _)).trans (avg_bind' ..).symm
end Swap
end MoulinUnaided.Whole.SeedLayer
