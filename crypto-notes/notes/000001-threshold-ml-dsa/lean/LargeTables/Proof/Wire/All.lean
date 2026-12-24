import LargeTables.Proof.Wire.Forger
import LargeTables.Proof.Wire.Whole
import LargeTables.Proof.Wire.Counts
import LargeTables.Proof.Wire.Numbers
import LargeTables.Proof.Wire.Honest.Top
import LargeTables.Proof.Signer.All

/-! # The theorems on messages -/
namespace LargeTables.Wire

theorem onMessages : UnforgeableOnMessages := onMessages_of translates translatorCalls Signer.shown Signer.unforgeable'
theorem numbersOnMessages : NumbersOnMessages := numbers_of translates translatorCalls Signer.shown Signer.noise Signer.inNumbers'

end LargeTables.Wire
