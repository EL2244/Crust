import Coordinator.Terms
import Honest.Code
/-! The terms of the statements are those of the specification. -/
namespace Threshold.Moulin.Out
theorem cut_is : Terms.cut = Spec.cut := rfl
theorem codesOf_is : Terms.codesOf = Spec.codesOf := rfl
theorem selected_is : Terms.selected = Hon.selected := rfl
theorem tests_is : Terms.Tests = Hon.Tests := rfl
end Threshold.Moulin.Out
