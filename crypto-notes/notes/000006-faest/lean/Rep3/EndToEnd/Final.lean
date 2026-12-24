import Rep3.EndToEnd.Menu
import Rep3.EndToEnd.Quantum
import Rep3.EndToEnd.AdaptiveQuantum
import Rep3.EndToEnd.Layouts
import Rep3.EndToEnd.Sanity
import Rep3.Protocol.Main
import Rep3.Protocol.Plain
import Rep3.Protocol.Completes
import Rep3.Circuit.All
/-! The theorems of `Spec/EndToEnd.lean`. -/
namespace Faest.Rep3.E2E

theorem unforgeable : Unforgeable := fun D L hD v => composes (D.running L) _ hD (realised Three.secure v)
theorem quantumUnforgeable : QuantumUnforgeable := fun D L hD v => quantumComposes (D.running L) _ hD (realised Three.secure v)
theorem adaptiveUnforgeable : AdaptiveUnforgeable := fun D L hD v => Adaptive.adaptiveComposes (D.running L) _ hD (realised Three.secure v)
theorem quantumAdaptiveUnforgeable : QuantumAdaptiveUnforgeable := fun D L hD v =>
  Adaptive.quantumAdaptiveComposes (D.running L) _ hD (realised Three.secure v)

theorem deploymentsComplete : DeploymentsComplete := fun D L _ v ident => by
  have h (job : Job) (pk) : ∃ s, job.Proper → Sanity.Completes ((D.running L).protocol job pk) ((D.running L).program job pk) ident s := by
    by_cases p : job.Proper
    · obtain ⟨s, h⟩ := Three.completes (v job pk ident p)
      exact ⟨s, fun _ => by cases job <;> exact h⟩
    · exact ⟨[], (absurd · p)⟩
  exact ⟨fun job pk => (h job pk).choose, fun job pk => (h job pk).choose_spec⟩

theorem ourListingsQualify : OurListingsQualify := qualify presignListingValid keyGenListingValid
theorem layoutsQualify : LayoutsQualify := layoutsQualify_of Three.secure

end Faest.Rep3.E2E
