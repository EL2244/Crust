import Graupel.Proof.Resharing.KeySends
import Graupel.Proof.Resharing.LastMessageMain
import Graupel.Proof.Resharing.Main
open Common
/-! # Graupel across resharing: the claims down to one capsule -/
namespace Graupel.Reshare
variable {n ε a b m c : ℝ}
attribute [local irreducible] rings Law.Calls outer outerCca Keeps
theorem bound_outer (h : a ≤ b) : bound n ε a m c ≤ bound n ε b m c := by unfold bound; linarith
theorem quantumBound_outer (h : a ≤ b) : quantumBound n ε a m c ≤ quantumBound n ε b m c := by unfold quantumBound; linarith
theorem Top.unforgeableFromCca : UnforgeableFromCca := fun E L kem F C ε ρ cap A qH M fits pos right calls =>
  have le (moment) := Keys.kemTerm E L kem F C moment A ρ cap
  ⟨fun k => (unforgeable E L kem F C ε A qH M fits pos right calls).trans (bound_outer (le _ k)),
    fun k => (unforgeableAtLastMessage E L kem F C ε A qH M fits pos right calls).trans (bound_outer (le _ k))⟩
theorem Top.quantumUnforgeableFromCca : QuantumUnforgeableFromCca := fun E L kem F C ε ρ cap B q d h M fits pos right caps sends =>
  have le (moment) := Keys.kemTerm E L kem F C moment B.shadow ρ cap
  ⟨fun k => (quantumUnforgeable E L kem F C ε B q d h M fits pos right caps sends).trans (quantumBound_outer (le _ k)),
    fun k => (quantumUnforgeableAtLastMessage E L kem F C ε B q d h M fits pos right caps sends).trans (quantumBound_outer (le _ k))⟩
end Graupel.Reshare
