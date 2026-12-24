import Rime.Main
import Rime.TwoSigners.Witness
/-! # Rime for two signers in one round trip: the theorems -/
namespace Rime.TwoSigners.Main
theorem same : Same := TwoSigners.same
theorem carried : Carried := TwoSigners.carried
theorem numbers : Numbers := TwoSigners.numbers Rime.unforgeable.1
theorem numbersBound : NumbersBound := TwoSigners.numbersBound BoundSessions.unforgeable.1
theorem quantumBounds : QuantumBounds := TwoSigners.quantumBounds Rime.unforgeable.2.2.2.2.1 BoundSessions.unforgeable.2.2.2.1
theorem witnesses : Forms ∧ Members ∧ Answers ∧ Onto ∧ Doubles := ⟨forms, members, answers, onto, doubles⟩
end Rime.TwoSigners.Main
