import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.Bridge
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Whole.Commit.Seed
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.SeedLayer
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazyT_bind lazyT_map lazy_bind)
open Common.Hop (val)
open _root_.Common (odds Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab nil avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside)
variable {G : Setup} {F : Face G} {α β κ : Type}

variable (K : Taking F α)
def start (f : F.I → K.σ → Tab K.V → ℝ≥0∞) : ℝ≥0∞ := avg (lazyT K.ν K.init fun _ => none) fun y => f y.1.1.2 y.1.2 y.2
theorem avg_start {Y : Type} (k : M Y) (f : Y → F.I → K.σ → Prog K.Z K.V β) (g : β × Tab K.V → ℝ≥0∞) :
    avg (lazyT K.ν (draws k >>= fun s => K.init >>= fun y => f s y.1.2 y.2) fun _ => none) g =
      avg (distM 0 k) fun s => start K fun i w T => avg (lazyT K.ν (f s i w) T) g := by
  simp only [start, lazyT_bind, Bridge.lazyT_draws, avg_bind', avg_map]
end MoulinUnaided.Whole.SeedLayer
