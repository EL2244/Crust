import Refine.MoulinSealed.Proof.Inner
import Refine.MoulinSealed.Proof.Join
import Refine.MoulinSealed.Witness.Desk
import Refine.MoulinSealed.Witness.Start
namespace Refine.MoulinSealed

/-- The premises of the claims can be met: each outer test fails on some reply and each string meets a test, a batch starts, a party greets,
a sealed message leaves on both sides of the join, and the coordinator opens what three parties seal. -/
theorem met : Stands ∧ Covers ∧ Starts ∧ Greets ∧ Departs ∧ Unseals := ⟨stands, covers, starts, greets_met, departs fun hw _ _ _ =>
  have L := layer_claim hw; join_claim _ _ L (batch_claim L _) (inner_claim hw (batch_claim L _)), unseals⟩
end Refine.MoulinSealed
