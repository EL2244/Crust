import Graupel.Adaptive.Whole.Proof.NumJoin
import Graupel.Adaptive.Whole.Statement.Costs
/-! # Graupel under adaptive corruption: the counts of the reductions' calls -/
noncomputable section
namespace Graupel.Falls
open Common

attribute [local irreducible] Law.Calls Proof.Whole.Costs in
theorem costs_of (h1 : Fronted) (h2 : Imitated) (h3 : Sums.Paid) : Adaptive.Costs := fun _ _ _ _ _ _ _ rel t l l' b =>
  ⟨Signer.opening_asks rel _, Signer.circular_asks rel _, Signer.asks_blocks rel _, Signer.asks_lock rel _, fun x =>
    Law.calls_mono (Signer.asks_forger rel _ (central_costs h1 h2 h3 t l l' b 1 0 35) x) (by rw [Nat.max_zero]; omega)⟩
end Graupel.Falls
