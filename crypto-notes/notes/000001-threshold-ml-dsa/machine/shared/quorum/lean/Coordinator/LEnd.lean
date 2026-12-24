import Coordinator.LLineF
import Coordinator.LList
import Coordinator.JLaidP
import CoordinatorProg.LineAll
/-! The end theorems on batches. -/
namespace Threshold.Moulin.Out
noncomputable def reductionB (α : Type) := L.reduceB α JCode.entry fits
/-- **The coordinator's record gives rid, th, commitments and holders of the ready stores.** -/
theorem agrees : Agrees JCode.entry JCode.batchCoord (reductionB _) := L.agrees_of (room_eq ▸ JPf.refines) laid L.laidB JPf.Ln.batchCoord_runs
/-- **No honest party is named on its answers in a batch.** -/
theorem lines : Lines JCode.entry JCode.batchCoord (reductionB _) := L.lines_of (room_eq ▸ JPf.refines) L.ids (fun _ _ _ _ => id) JPf.Ln.batchCoord_runs
/-- **No honest holder is named on the lists of round 19.** -/
theorem lists : Lists JCode.entry JCode.batchCoord (reductionB _) := L.lists_of (room_eq ▸ JPf.refines) L.laidB JPf.Ln.batchCoord_runs
/-- On the stores that they have made, the programs of the coordinator give the verdicts of Coordinator/Ledger.lean on all answers, without a fault. Byte 0 of
the record is its round. -/
theorem batchCoords : ∃ Rep Run, L.BatchCoords JCode.batchCoord Rep Run ∧ ∀ o x p, Rep o x p → p.headD 0 = x.elim 0 (·.2.round) :=
  ⟨_, _, JPf.Ln.batchCoord_runs, fun _ x p h => by
    cases x
    · exact h.2.2
    · exact (by cases p <;> rfl : p.headD 0 = Lang.rd p.toArray 0).trans h.round.1⟩
end Threshold.Moulin.Out
