import Aggregate.RingForm.Statement.OnCalls
import Aggregate.RingForm.Main
/-! The inner game as an event among calls: fidelity, binding, the events and the roots, joined. -/
noncomputable section
namespace Aggregate.RingForm
open Classical

theorem onCalls : OnCalls := by
  intro F₀ file P sol b S Z hp
  have hf := fidelity F₀ file P sol b S hp
  refine (wins_le_add Z fun h y ⟨T₀, hz, hT⟩ hw => ?_).trans
    (add_le_add ((wins_wide Z (Streams.narrow source)).trans decodes.2) le_rfl)
  by_cases hn : Streams.narrow source h.trapdoor T₀
  · exact .inr ⟨hw.1, chained F₀ file P sol b S hp h y hw.1, events F₀ file P sol b S hp h.public y
      ((hf h y hw.1).2.2.2.imp_left fun a => ⟨a, Aggregate.Proof.false_of_won hf decodes.1 hz hT hn hw⟩)⟩
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])
end Aggregate.RingForm
