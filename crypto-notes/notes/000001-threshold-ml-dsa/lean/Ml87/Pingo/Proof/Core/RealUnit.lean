import Ml87.Pingo.Proof.Core.RealMid
import Ml87.Pingo.Proof.Core.RealTail
-- A copy of `Ml87.Glaze.JointTest.Proof.RealUnit` with the bits of a cell free.
/-! # One attempt of the game against the middle host, and a rare event -/
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Test _root_.JointTest.Units
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {good : T.Known → Key → Prop} {n : Figures} (meets : T.Meets good n) {κ : T.Known} {k : Key} (hk : good κ k)
  (ball : Dig → Out)
include meets hk
/-- The moment on replies with no mark, with the charge `M` at a release. -/
theorem real_mid (u : Prog T.Act Act.Full Unit) (_hu : NoDraw u) :
    value (T.realUnit κ k ball) (T.midUnit κ k ball) (fun _ r => ¬ r.2.2) (fun x r => x.Released r.1) n.α (.ofReal n.M) u
      (point none) (point none) ≤ .ofReal (n.Z * n.k ^ n.h) ^ n.α :=
  View.mid_le meets hk u
/-- A release outside the safe case is rare. -/
theorem real_tail (u : Prog T.Act Act.Full Unit) :
    faulty (T.realUnit κ k ball) (fun _ r => ¬ r.2.2) u none ≤ .ofReal (n.k ^ n.h * n.tail) :=
  View.tail_le meets hk u
end Ml87.Pingo.Proof
