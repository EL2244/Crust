import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Controls.RunShowEnd
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def t3 : Task G3 := .batch univ ⟨0, 0, 0, default, 0⟩ 4
def hubBody : Response G3 → Message G3 | .sent b => b | _ => {}
def hubKeys : Response G3 → Party G3 → PairStreams × PairStreams | .disclosed k _ => k | _ => 0
theorem t3_ok : t3.Ok := by
  refine ⟨fun j _ => mem_filter.2 ⟨mem_univ _, rfl⟩, ⟨s0, mem_univ _⟩, ⟨?_, by decide, by decide⟩, by decide, by decide,
    by decide⟩
  show G3.minBatch 0 ≤ #(univ : Finset (Party G3)); rw [card_univ, Fintype.card_fin]; decide

end MoulinHelped.Ablation.Game
