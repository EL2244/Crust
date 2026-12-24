import Block.Engine.Proof.Witness.Calm
import Block.Engine.Proof.Witness.Copy
import Block.Engine.Proof.Witness.Decl
import Block.Engine.Proof.Witness.Enter
import Block.Engine.Proof.Witness.Gate
import Block.Engine.Proof.Witness.Own
import Block.Engine.Proof.Witness.SmallReach
import Block.Engine.Proof.Witness.Sum
namespace MoulinBlock.Engine.Witness

theorem honest_runs : Copied ∧ Own ∧ Sums ∧ Passes ∧ Declines ∧ Completes ∧ Enters ∧ Passable :=
  have calm := calm_holds ownR sums_hold
  ⟨copied, own, sums_hold, passes ownR sums_hold rangedOf, declines, completes calm declines rangedOf lifts, enters,
    gates enters calm reaches lifts rangedOf⟩
end MoulinBlock.Engine.Witness
