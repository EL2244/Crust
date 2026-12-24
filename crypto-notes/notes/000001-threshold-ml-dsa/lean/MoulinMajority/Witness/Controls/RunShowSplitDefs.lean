import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Controls.RunShowEnd
import MoulinMajority.Witness.Controls.RunShowSplitDith
import MoulinMajority.Witness.Runs.Pass
open Common.Hop
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {U : Above G}

def splitMode {U : Above G3} (μ : Mode G3 (Laws U)) (T : Table G3) (δ : Party G3 → ℕ → Pair) : Mode G3 (Laws U) :=
  fixDith (fixDith (fixDith (μ.fixT 0 T) s0 (δ s0)) s1' (δ s1')) s2 (δ s2)
def dithLaw3 : PMF (ℕ → Pair) := nth <$> each 64 fun _ => dither (G3.roundingRow 0)
def dithsLaw3 : PMF (Party G3 → ℕ → Pair) := do
  let d0 ← dithLaw3; let d1 ← dithLaw3; let d2 ← dithLaw3; pure fun j => if j = s0 then d0 else if j = s1' then d1 else d2

theorem table_split (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U))
    (hμ : ∀ w, μ.table w = U.pick (unif (Table G))) {α : Type} (fin : α → World G × U.σ → ℝ≥0∞)
    (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) :
    Hop.val (stepC mem lock ρ μ) fin A z = avg (unif (Table G)) fun T => Hop.val (stepC mem lock ρ (μ.fixT 0 T)) fin A z :=
  table_split' mem lock ρ μ hμ fin A z

theorem dith_split (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (j : Party G) (D : PMF (ℕ → Pair))
    (hμ : ∀ w a, a.party = j → μ.dither w a = U.pick D) {α : Type} (fin : α → World G × U.σ → ℝ≥0∞)
    (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) :
    Hop.val (stepC mem lock ρ μ) fin A z = avg D fun v => Hop.val (stepC mem lock ρ (fixDith μ j v)) fin A z :=
  dith_split' mem lock ρ μ j D hμ fin A z
end MoulinMajority.Ablation.Game
