import WiderHalves.Gate.Statement
/-! # Servers gated by approvals: messages exist -/
namespace WiderHalves.Gate.Witness

/-- Two different messages exist, one under a context of the longest length. -/
theorem messages : ∃ x x' : Msg, x ≠ x' ∧ x.ctx.length = 255 :=
  ⟨⟨.replicate 255 0, [], List.length_replicate.trans_lt (by decide)⟩, ⟨[], [], by decide⟩,
    fun e => absurd (List.length_replicate.symm.trans (congrArg (·.ctx.length) e)) (by decide), List.length_replicate⟩

end WiderHalves.Gate.Witness
