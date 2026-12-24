import Block.Engine.Proof.Witness.Ctl
import Block.Engine.Proof.Witness.Honest
import Block.Engine.Proof.Witness.Pad
import Block.Engine.Proof.Witness.Programs
import Block.Engine.Proof.Witness.SmallFar
import Block.Engine.Proof.Witness.SmallIdle
import Block.Engine.Proof.Witness.SmallRange
/-! # Witnesses and controls for the engine's theorem -/
namespace MoulinBlock.Engine.Witness

theorem witnesses : Witnesses :=
  have ⟨a, b, c, d, e, f, g, h⟩ := honest_runs
  ⟨a, b, c, d, e, f, g, h, Ctl.needed_all.1, Ctl.needed_all.2, rangesNeeded, ownNeeded, idle, padded,
    playable, named⟩
end MoulinBlock.Engine.Witness
