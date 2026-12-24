import Common.Tools.Encoding
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Gauss.Share.SplitBase
import Moulin.Proof.Signer.Whole.Base
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Common.Hop (Tools Apart logger)
open Common (Gains Sends)
open Shared.Gauss.Share (leaves_logger calls_lower mass_dig)
open Common.Hop.Tools (collide_le)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

def watched : Ora → Bool | .h _ => true | _ => false
def mark : (z : Ora) → z.Ans → Bytes | .h _, o => take 64 o | _, _ => []
theorem take_mass (d : Bytes) : (unif Out).toOuterMeasure {o | take 64 o = d} ≤ .ofReal (1 / 2 ^ 512) := by
  let f : Out →+ Dig := ⟨⟨fun o i => o (i.castLE (by decide)), rfl⟩, fun _ _ => rfl⟩
  have onto : Surjective f := fun y => ⟨fun i => if h : i.val < 64 then y ⟨i, h⟩ else 0, funext fun i => dif_pos i.2⟩
  refine le_trans (PMF.toOuterMeasure_mono _ fun o h => ?_)
    (mass_dig (unif Out) f (ext_mean fun g => (Hop.avg_map ..).trans (mean_unif_onto f onto g)) fun i => d.getD i 0)
  funext i
  have l : i.val < (take 64 o).length := by rw [length_take64]; exact i.2
  rw [← h.1, List.getD_eq_getElem _ _ l]
  simp only [take, List.getElem_take, List.getElem_ofFn]
  rfl
end Moulin.Proof.Up
