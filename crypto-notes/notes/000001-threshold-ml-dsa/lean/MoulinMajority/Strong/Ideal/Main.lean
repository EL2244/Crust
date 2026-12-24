import MoulinMajority.Strong.Proof.IdealTop
import MoulinMajority.Strong.Proof.Shapes
import MoulinMajority.Strong.Proof.IdealMet
/-! # The theorems on the count of releases at the ideal signer -/
namespace MoulinMajority.Strong.Ideal
theorem classical : Classical := ideal_classical
theorem quantum : Quantum := ideal_quantum
theorem forwarded : Forwarded := fun _ _ _ => rfl
theorem algorithms : Algorithms := Strong.algorithms
theorem stronger : Stronger := ideal_stronger
theorem counts : Counts := ideal_counts
theorem met : Met := ideal_met
theorem filter_passes : FilterPasses := ⟨passing, seeks⟩
end MoulinMajority.Strong.Ideal
