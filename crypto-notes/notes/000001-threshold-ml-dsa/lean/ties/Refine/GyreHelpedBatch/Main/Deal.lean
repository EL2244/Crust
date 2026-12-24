import Refine.GyreHelpedBatch.Proof.DealSend
import Refine.GyreHelpedBatch.Proof.DealTake
import Refine.GyreHelpedBatch.Proof.Table
/-! # Top theorem on dealing -/
namespace Refine.GyreHelpedBatch

theorem deals : Deals := fun _ _ _ hX _ _ h _ i keys _ rid phase nr nc dr dc hi hk sr sc =>
  ⟨dealings_spec h nr, fun hr hc =>
    have br := hr ▸ (dealings_le h.valid nr).trans sr
    have bc := hc ▸ (dealings_le h.valid nc).trans sc
    ⟨fun a a' ha => sent_count h a' i dr dc ha hi hr hc br bc, deal_spec hX h i keys rid phase dr dc hi hk hr hc br bc⟩,
    fun incoming _ _ hin due hown => receive_spec hX h i keys rid phase nr nc hi hk sr sc incoming hin due hown⟩
theorem oneTable : OneTable := oneTable_holds
end Refine.GyreHelpedBatch
