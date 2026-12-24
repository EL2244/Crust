import MoulinUnaided.Carries.Proof.Honest.CtlCarry
import MoulinUnaided.Carries.Proof.Honest.Honest
import MoulinUnaided.Carries.Proof.Honest.Pad
import MoulinUnaided.Carries.Proof.Honest.SmallFar
import MoulinUnaided.Carries.Proof.Honest.SmallIdle
import MoulinUnaided.Witness.Engine
/-! # Witnesses and controls for the engine with carries -/
namespace MoulinUnaided.Engine.Witness

theorem witnessesC : WitnessesC :=
  have ⟨a, b, c, d, e, f, g⟩ := honest_runsC
  ⟨a, b, c, d, e, f, g, Ctl.needed_allC.1, Ctl.needed_allC.2, Ctl.falseCarry, rangesNeeded, ownNeededC, idleC, paddedC⟩
end MoulinUnaided.Engine.Witness
