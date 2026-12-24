import ExactSeeds.Robust.Proof.Top
import ExactSeeds.Robust.Proof.TopApproved
import ExactSeeds.Robust.Proof.TopCalls
import ExactSeeds.Robust.Proof.TopCosts
import ExactSeeds.Robust.Proof.Premises
/-! # The claims on the robust form on points -/
namespace ExactSeeds.Robust

theorem realizes : Realizes := Proof.realizes
theorem to_values : ToValues := Proof.toValues
theorem on_points : OnPoints := Proof.onPoints
theorem rows_are_messages : RowsAreMessages := Proof.rowsAreMessages
theorem approved_on_points : ApprovedOnPoints := Proof.approvedOnPoints
theorem oracle_calls : OracleCalls := Proof.oracleCalls
theorem costs : Costs := Proof.costs
theorem premises_met : PremisesMet := Proof.premisesMet
theorem bound_size : BoundSize := Proof.boundSize
theorem as_written : AsWritten := Proof.pointsAsWritten
theorem at_design : AtDesign := Proof.pointsAtDesign
end ExactSeeds.Robust
