import Aggregate.Unregistered.Statement.OnCalls
import Aggregate.Unregistered.Main
/-! The inner game as an event among calls: fidelity, binding, the events and the roots, joined. -/
noncomputable section
namespace Aggregate.Unregistered
open Classical

theorem onCalls : OnCalls := by
  intro ts key file P b S Z hp
  have hf := fidelity ts key file P b S hp
  refine (wins_le_add Z fun h y ⟨T₀, hz, hT⟩ hw => ?_).trans
    ((add_le_add ((wins_wide Z (Streams.narrow (Streams.pairs 1008))).trans wide_zero) le_rfl).trans (zero_add _).le)
  by_cases hn : Streams.narrow (Streams.pairs 1008) h.trapdoor T₀
  · exact .inr ⟨hw.1, chained ts key file P b S hp h y hw.1, events ts key file P b S hp h.public y
      ((hf h y hw.1).2.2.2.imp_left fun a => ⟨a, Aggregate.Proof.false_of_won hf binds hz hT hn hw⟩)⟩
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])
end Aggregate.Unregistered
