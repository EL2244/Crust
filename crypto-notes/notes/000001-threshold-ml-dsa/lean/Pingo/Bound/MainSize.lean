import Pingo.Bound.Proof.Size
/-! # Pingo: the theorems on the size of `Z` and of the tail -/
namespace Pingo.Bound

theorem rowLack : RowLack := Proof.rowLack
theorem rowTail : RowTail := Proof.rowTail'
theorem finite : Finite := Proof.finite
theorem ownLack : OwnLack := Proof.ownLack
theorem farTerms : FarTerms := Proof.farTerms
end Pingo.Bound
