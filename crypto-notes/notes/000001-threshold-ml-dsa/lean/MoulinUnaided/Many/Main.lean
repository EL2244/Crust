import MoulinUnaided.Proof.Many.Quantum
import MoulinUnaided.Witness.ManyKeys
import MoulinUnaided.Main
import MoulinUnaided.Quantum.Main
/-! # The theorems on many key generations -/
namespace MoulinUnaided.Many.Main

theorem many_keys : ManyKeys := manyKeys
theorem one_key : OneKey := oneKey
theorem cheap : CheapKeys := cheapKeys
theorem composes : ManyComposes := fun h => manySecure_of (MoulinUnaided.composes h)
theorem added_terms : ManySmall := manySmall
theorem played : Quantum.ManyPlayed := Quantum.manyPlayed
theorem quantum_keys : Quantum.ManyKeys := Quantum.manyKeys
theorem quantum_composes : Quantum.ManyComposes := fun h => Quantum.manySecure_of (Quantum.Main.composes h).1
theorem second_key : Witness.SecondKey := Witness.secondKey
theorem guess_needed : ¬ Witness.OneGuess := Witness.guessNeeded
end MoulinUnaided.Many.Main
