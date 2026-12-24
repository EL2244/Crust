import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunWalkHeard
/-! # The run beside a corrupt member: KeyTop -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
theorem trio_on_zero : (trio 1).members 0 = univ := by ext j; simp [Setup.members, trio]
end MoulinMajority.Witness.Beside
