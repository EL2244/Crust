import MoulinMajority.Counted.Proof.Coordinator.HubEnter
import MoulinMajority.Counted.Proof.Coordinator.HubStep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} (k : Kit G)

abbrev planFee : Programs.Poly := (stepFee.add enterFee).add slack
theorem plan_made : Made (2 ^ 29 + 2 ^ 27 + 2 ^ 19) fun c => ∀ E β π [Lends E G k β π] δ φ z m ψ [Searches E z m ψ] j (a : ByteBlame.CorruptReply G) (s : Stage G) wa ws,
    m + 2 ^ 30 ≤ β → j < 2 ^ 290 → act z m a wa → stage β j s ws → Ex E δ (wiredPort β φ) (pair wa ws) (s.plan a) (next β (j + 1)) c
      (planFee.at β π φ + (2 ^ 9 * ψ + s.spend * replayFee π)) :=
  ⟨_, fun E β π _ δ φ z m ψ _ j a s wa ws e _ h h' => Safe.exLe (Safe.exBind ((step_proved k).spec E β π δ φ z m ψ j a s wa ws e h h')
    fun y => (enter_proved k).call y.a (ev_snd y.ok)) (paid_with (P := stepFee.add enterFee) (2 ^ 4) (by decide +kernel)
      (by rw [at_add stepFee]; omega)), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Coordinator
