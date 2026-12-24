import Refine.PingoHelped.Proof.Desk.PoolsSteps
import Refine.PingoHelped.Proof.Desk.PoolsCells
import Refine.PingoHelped.Proof.Desk.Relay
/-! # The calls of the coordinator on a pool -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session After)
open List (range finRange ofFn)

theorem pools : Pools := fun hw _ _ _ _ x h =>
  ⟨(spec_ok _).2 (by rw [deref_val]; exact h.group.2.1), named_did hw h x, coins_did hw h x, rooted_did hw h x, tossed_did hw h x,
    fun b => ⟨commit_spec b, keepers_spec h b, desk_actives h b, committed_spec hw h b x⟩⟩

end Refine.PingoHelped
