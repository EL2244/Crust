import Moulin.Proof.Correct
/-! # The theorems on correctness -/
namespace Moulin

theorem lift_sums : Correct.Lifts := Correct.lifts
theorem lift_form : Correct.LiftForm := Correct.liftForm
theorem packing_adds : Correct.Unpacks := Correct.unpacks
theorem rounded_pieces : Correct.Buckets := Correct.buckets
theorem response_adds : Correct.Reduces := Correct.reduces
theorem hints_verify : Correct.Verifies := Correct.verifies
theorem honest_attempt : Correct.Honest := Correct.honest
theorem honest_nonce : Correct.Nonce := Correct.nonce

end Moulin
