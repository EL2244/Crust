import Rep3.Protocol.Assemble
import Rep3.Protocol.Agree
import Rep3.Protocol.Causal
import Rep3.Protocol.Check
import Rep3.Protocol.Honest
import Rep3.Protocol.Miss
import Rep3.Protocol.Privacy
import Rep3.Protocol.Tags
import Rep3.Protocol.Value
/-! The theorem of `Rep3/Spec/Statement.lean`. `Defs.lean` states its steps. -/
namespace Faest.Rep3.Three

theorem secure : Secure :=
  have value := valueStep checkStep
  Asm.secure ⟨orderStep, causalStep, tagStep, missStep checkStep value causalStep, privacyStep checkStep value, setupStep, scriptStep,
    agreeStep value orderStep, honestStep checkStep, readsStep⟩

/-- info: 'Faest.Rep3.Three.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms secure

end Faest.Rep3.Three
