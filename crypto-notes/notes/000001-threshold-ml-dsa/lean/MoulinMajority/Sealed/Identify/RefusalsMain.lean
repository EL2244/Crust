import MoulinMajority.Sealed.Identify.Proof.RefuseTop
import MoulinMajority.Sealed.Identify.Proof.RefuseCarry
import MoulinMajority.Sealed.Identify.Proof.RefuseFigures
import MoulinMajority.Sealed.Identify.Proof.RefuseLabel
import MoulinMajority.Sealed.Identify.Proof.SaltTop
/-! # The theorems on refusals -/
namespace MoulinMajority.Sealed.Identify
theorem few_refusals : FewRefusals := Spurn.refusals_of Refuse.refuseBelow Salt.fromTable Salt.saltedCalls Salt.straysRare Sure.spurns
theorem few_refusals_alone : FewRefusalsAlone := Spurn.refusalsAlone few_refusals
theorem refusal_figures : RefusalFigures := Spurn.refusalFigures
end MoulinMajority.Sealed.Identify
