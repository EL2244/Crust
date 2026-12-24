import Aggregate.Callers.Statement.OnCalls
import Aggregate.Callers.Main
import Aggregate.Built.Proof.OnCalls
/-! The join of the rules for callers with the event among calls. -/
namespace Aggregate.Callers
theorem onCalls (X : Texts Common.Bytes) : OnCalls X := fun hX F₀ file P sol hs hp b S U kept A n hn =>
  have h := onLayers X hX _ sol hs b S U kept A n hn
  have low := (Built.onCalls F₀ file P sol b S hp).1
  ⟨h.1.trans (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun _ _ => add_le_add le_rfl (low _)) le_rfl)),
    h.2.trans (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun _ _ => add_le_add le_rfl (low _)) le_rfl))⟩
end Aggregate.Callers
