import Graupel.Proof.Resharing.HandAll
import Graupel.Proof.Resharing.KeyXor
import Graupel.Proof.Resharing.LiveSort
import Graupel.Proof.Resharing.NumJoin
import Graupel.Proof.Resharing.OutReal
import Graupel.Proof.Resharing.PlaceAll
import Graupel.Proof.Resharing.TopAll
/-! # Graupel across resharing: the claims -/
namespace Graupel.Reshare
theorem claims : Unforgeable ∧ QuantumUnforgeable :=
  claims_of layered Keys.lasting Keys.capsules Keys.derived Keys.tagged tests fresh places mus
    (Mirror.mirrors_of_hands Runs.sorted_ge Mirror.hands)
theorem Top.unforgeable : Unforgeable := claims.1
theorem Top.quantumUnforgeable : QuantumUnforgeable := claims.2
end Graupel.Reshare
