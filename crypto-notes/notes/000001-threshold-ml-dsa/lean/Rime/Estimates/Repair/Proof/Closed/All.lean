import Rime.Estimates.Repair.Proof.Game.Byte
import Rime.Estimates.Repair.Witness.Idle.Base
namespace Rime.Estimates.Repair.Closed
/-- The bound with numbers, for all caps on repair, and its figures. -/
theorem claims : (∀ [Caps], Claim) ∧ Figures := ⟨claim_of Plain.Bytes.claims.2.2.1.2.1 Num.claims, figures⟩
/-- The values of the bound for an idle adversary, and a place where it passes 1. -/
theorem witnessed : Idle ∧ Reaches := ⟨idle, reaches⟩
end Rime.Estimates.Repair.Closed
