import LowerBounds.Reject.Talk.Calls.Proof.Bound
import LowerBounds.Reject.Talk.Calls.Proof.Numbers
/-! # Talk with calls to ideal functionalities: the theorems -/
namespace LowerBounds.Reject.Talk

/-- Each set of parties with no edge inside pays the price of local tests, one factor for each member. -/
theorem fixedGraph : FixedGraph := fixedGraph_holds

/-- The same bound in terms of the set's size and its share of the nonce's variance. -/
theorem fixedGraphSize : FixedGraphSize := fixedGraphSize_holds

/-- If the run chooses its calls and leaves one of `N` sets apart, the bound grows by a factor `N` at most. -/
theorem chosenCalls : ChosenCalls := chosenCalls_holds

/-- The counts of attempts at 17 parties, for fixed graphs and for calls that the run chooses. -/
theorem attempts17 : Attempts17 := attempts17_of fixedGraphSize_holds chosenCalls_holds

end LowerBounds.Reject.Talk
