import CoordinatorProg.Cost
import CoordinatorProg.DisputeCoordCall
import CoordinatorProg.DisputeCoordTake
import CoordinatorProg.DisputeCoordNext
/-! The program of the coordinator in a dispute follows its function. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical

theorem sits : Sits JCode.disputeCoord RepC :=
  ⟨disputeCoord_open, disputeCoord_take, disputeCoord_next, disputeCoord_call, disputeCoord_bytes, fun x _ h => by have k := h.key.2; rw [h.ok.lens.2.1] at k; exact k.symm,
    CoordinatorProg.disputeCoord_cost⟩
end Threshold.JPf
