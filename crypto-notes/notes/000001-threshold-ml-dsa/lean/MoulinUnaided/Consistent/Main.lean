import MoulinUnaided.Proof.Consistent.Top
import MoulinUnaided.Witness.Consistent
import MoulinUnaided.Witness.Unfit
/-! # The theorems on key consistency -/
namespace MoulinUnaided.Consistent

theorem agreement : Agreement := MoulinUnaided.agreement
theorem many_agreement : ManyAgreement := Many.manyAgreement
theorem truth : Truth := MoulinUnaided.truth
theorem many_truth : ManyTruth := Many.manyTruth
theorem keeps : Witness.Keeps := Witness.keeps
theorem can_be_false : ¬ Witness.NeverFalse := Witness.canBeFalse
theorem needs_fit : Witness.Unfit.Fails := Witness.Unfit.fails
end MoulinUnaided.Consistent
