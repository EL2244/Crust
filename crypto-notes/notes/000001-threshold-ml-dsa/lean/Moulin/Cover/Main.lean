import Moulin.Proof.Reloading
/-! # The theorems on the MAC check, the cover and conditional release -/
namespace Moulin

theorem cover_fieldSize : Cover.FieldSize := Cover.fieldSize
theorem field_product : Cover.FieldProduct := Cover.fieldProduct
theorem cover_sums : Cover.Sums := Cover.sums
theorem mac_check : Cover.MacCheck := Cover.macCheck
theorem cover_hides : Cover.Hides := Cover.hides
theorem opened_digits : Cover.OpenedDigits := Cover.openedDigits
theorem opened_value : Cover.OpenedValue := Cover.openedValue
theorem accept_bit : Cover.AcceptBit := Cover.acceptBit
theorem loading_test : Cover.Loading := Cover.loading
theorem loading_repeated : Cover.Reloading := Cover.reloading
theorem conditional_release : Cover.Release := Cover.release
theorem cover_numbers : Cover.Numbers := Cover.numbers

end Moulin
