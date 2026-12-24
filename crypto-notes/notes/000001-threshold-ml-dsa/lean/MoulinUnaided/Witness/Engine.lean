import MoulinUnaided.Proof.EngineWitness.Ctl
import MoulinUnaided.Proof.EngineWitness.Honest
import MoulinUnaided.Proof.EngineWitness.Pad
import MoulinUnaided.Proof.EngineWitness.SmallFar
import MoulinUnaided.Proof.EngineWitness.SmallIdle
import MoulinUnaided.Proof.EngineWitness.SmallRange
/-! # Witnesses and controls for the engine's theorem -/
namespace MoulinUnaided.Engine.Witness

theorem witnesses : Witnesses :=
  have ⟨a, b, c, d, e, f, g, h⟩ := honest_runs
  ⟨a, b, c, d, e, f, g, h, Ctl.needed_all.1, Ctl.needed_all.2, rangesNeeded, ownNeeded, idle, padded⟩
end MoulinUnaided.Engine.Witness
