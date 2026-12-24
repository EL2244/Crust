import Block.Proof.Many.Quantum
import Block.Witness.ManyQuantum
import Block.Witness.TwoKeys
import Block.Quantum.Main
/-! # The theorems on blocks with many key generations -/
namespace Block.Many.Main

theorem many_keys : ManyKeys := manyKeys
theorem one_key : OneKey := oneKey
theorem cheap : CheapKeys := cheapKeys
theorem composes : ManyComposes := manyComposes
theorem secure_many : ManyLines := manyLines secure secure_wide
theorem added_terms : ManySmall := manySmall
theorem in_numbers : ManyFigure := manyFigure Block.in_numbers
theorem all_resharings : AllResharings := allResharings
theorem played : Quantum.ManyPlayed := Quantum.manyPlayed
theorem quantum_keys : Quantum.ManyKeys := Quantum.manyKeys
theorem quantum_secure : Quantum.ManyLines := Quantum.manyLines Quantum.Main.secure Quantum.Main.at_stock
theorem second_key : Witness.SecondKey := Witness.secondKey
theorem two_live : Witness.TwoLive := Witness.twoLive
theorem guess_needed : ¬ Witness.OneGuess := Witness.guessNeeded
theorem homed : Witness.Homed := Witness.homed
theorem refuses : Witness.Refuses := Witness.refuses
theorem probes_later : Quantum.Witness.ProbesLater := Quantum.Witness.probesLater
end Block.Many.Main
