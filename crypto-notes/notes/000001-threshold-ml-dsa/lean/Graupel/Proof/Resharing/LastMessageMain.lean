import Graupel.Proof.LastMessage.EndAll
import Graupel.Proof.LastMessage.QuietSign
import Graupel.Proof.Resharing.HandAll
import Graupel.Proof.Resharing.KeyXor
import Graupel.Proof.Resharing.LastMessageNum
import Graupel.Proof.Resharing.LastMessageTop
import Graupel.Proof.Resharing.LiveSort
import Graupel.Proof.Resharing.OutReal
import Graupel.Proof.Resharing.PlaceAll
open Graupel.LastMessage
/-! # Graupel across resharing: the claims counted at the last message -/
namespace Graupel.Reshare
theorem hops : Hops := ⟨layered, Keys.lasting, Keys.capsules, Keys.derived, Keys.tagged, tests, fresh, places, mus,
  Mirror.mirrors_of_hands Runs.sorted_ge Mirror.hands, limits_pass, ranged⟩
theorem LastMessage.mirrored : LastMessage.Mirrored := fun _ _ _ _ _ A fits => Mirror.late_mirrors Runs.sorted_ge Mirror.hands fits A
theorem Top.unforgeableAtLastMessage : UnforgeableAtLastMessage := LastMessage.classical hops LastMessage.mirrored ending silenced
theorem Top.quantumUnforgeableAtLastMessage : QuantumUnforgeableAtLastMessage := LastMessage.quantum hops LastMessage.mirrored ending silenced
end Graupel.Reshare
