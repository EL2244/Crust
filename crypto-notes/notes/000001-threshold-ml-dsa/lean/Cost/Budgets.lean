import Cost.Proof.DesignCharges
import Cost.Proof.QueryFloor
/-! # Controls on the budgets, prices and counts in the claims on cost -/
namespace Cost.Budgets.Main
theorem parts : Worst ∧ Fees ∧ Parts ∧ Junk := ⟨worst, fees, Budgets.parts, junk⟩
theorem circuits : Units ∧ Cells ∧ OneCell := ⟨units, cells, oneCell⟩
theorem ladder : Tolls ∧ Forwarding ∧ Clauses ∧ Tables ∧ EndPaid ∧ Capping :=
  ⟨tolls, forwarding, clauses, tables, endPaid, capping⟩
theorem designs : Libraries ∧ OfNilas ∧ OfRange ∧ OfSeeds ∧ OfLists ∧ OfFlurry ∧ OtherKinds :=
  ⟨libraries, ofNilas, ofRange, ofSeeds, ofLists, ofFlurry, otherKinds⟩
theorem queries : NeedsQuery ∧ KeepsSlots := ⟨needsQuery, keepsSlots⟩
end Cost.Budgets.Main
