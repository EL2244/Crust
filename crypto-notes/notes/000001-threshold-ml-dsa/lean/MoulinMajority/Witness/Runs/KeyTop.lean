import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem trio_on_zero : (trio 1).members 0 = univ := by ext j; simp [Setup.members, trio]

end MoulinMajority.Witness
