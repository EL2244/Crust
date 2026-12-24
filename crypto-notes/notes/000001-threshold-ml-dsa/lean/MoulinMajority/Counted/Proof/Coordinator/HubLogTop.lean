import MoulinMajority.Counted.Proof.Coordinator.HubLogCert
import MoulinMajority.Counted.Proof.Coordinator.HubStub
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

def planPrice : Price := ⟨planFee.a, planFee.b + planFee.p, 0, 0, planFee.s, planFee.o⟩
theorem planned : Planned k (plan_made k).code planPrice (2 ^ 9) := fun E β π L δ φ z m ψ _ j a s wa ws e hj h h' =>
  Safe.exLe ((plan_made k).spec E β π δ φ z m ψ j a s wa ws e hj h h') (by
    have := Nat.mul_le_mul_left planFee.b L.large.2.1
    have q : planFee.q = 0 := by decide +kernel
    have m : planFee.m = 0 := by decide +kernel
    simp only [planPrice, Poly.at, Poly.pure, q, m, Nat.add_mul]; omega)
def hubPrice : Price := ⟨planPrice.a + Ending.flightFee.a + 70 * (planPrice.sec + planPrice.ora) + 2 ^ 24,
  planPrice.b + Ending.flightFee.p + 2 ^ 13, 128, 0, planPrice.sec, planPrice.ora⟩
abbrev hubText : ℕ := 2 ^ 29 + 2 ^ 27 + 2 ^ 20
theorem hub_cert : HubCert k hubText hubPrice (2 ^ 15) (2 ^ 9) := fun n hn => by
  obtain ⟨M, s, h⟩ := hub_of_plan (planned k) n hn
  exact ⟨M, s.trans (by have : (plan_made k).code.size ≤ 2 ^ 29 + 2 ^ 27 + 2 ^ 19 := (plan_made k).choose_spec.2; unfold hubText; omega), h⟩
end MoulinMajority.Counted.Cheaters.Coordinator
