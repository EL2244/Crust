import AllLive.Witness.SharpMain
import AllLive.Witness.SharpSum
import AllLive.Witness.SharpTails
/-! # The cost of a release and of an accept bit at the stock row for 3 of 5 -/
namespace AllLive.Witness

theorem sharp_costs : ∃ F : Figures stock3of5 3 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78 := sharp_of tailsOk sumOk
end AllLive.Witness
