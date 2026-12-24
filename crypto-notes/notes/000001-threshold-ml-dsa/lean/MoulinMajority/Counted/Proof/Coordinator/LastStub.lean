import MoulinMajority.Counted.Proof.Coordinator.LastProbe
import MoulinMajority.Counted.Proof.Coordinator.LastTop
import MoulinMajority.Counted.Proof.Programs.WireStub
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}

theorem last_cert (k : Kit G) (K : ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)) (hK : ∀ β j d w, K β j d w → logs β j d w.fst) :
    LastCert k K lost' (2 ^ 23) ⟨2 ^ 44, 2 ^ 21, 0, 0, 0, 21⟩ ⟨7 * 2 ^ 47 + 2 ^ 21, 2 ^ 12, 0, 0, 0, 1⟩ := last_proved k K hK
theorem probe_cert (k : Kit G) :
    ProbeCert k (2 ^ 26 + 2 ^ 14) 0 (2 ^ 21) (probing wirePrice) (probing refusedPrice) ⟨2 ^ 13, 0, 0, 0, 0, 1⟩ :=
  probe_of k (m := fun π => (2 ^ 21 + π) * (G.n + 1)) (fun _ _ _ _ => Wire.wires.recs) (wire_open k)
end MoulinMajority.Counted.Cheaters
