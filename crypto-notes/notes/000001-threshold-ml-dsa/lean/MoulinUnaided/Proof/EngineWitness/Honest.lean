import MoulinUnaided.Proof.EngineWitness.Calm
import MoulinUnaided.Proof.EngineWitness.Copy
import MoulinUnaided.Proof.EngineWitness.Decl
import MoulinUnaided.Proof.EngineWitness.Enter
import MoulinUnaided.Proof.EngineWitness.Gate
import MoulinUnaided.Proof.EngineWitness.Own
import MoulinUnaided.Proof.EngineWitness.SmallReach
import MoulinUnaided.Proof.EngineWitness.Sum
namespace MoulinUnaided.Engine.Witness

theorem honest_runs : Copied ∧ Own ∧ Sums ∧ Passes ∧ Declines ∧ Completes ∧ Enters ∧ Passable :=
  have calm := calm_holds ownR sums_hold
  ⟨copied, own, sums_hold, passes ownR sums_hold rangedOf, declines, completes calm declines rangedOf lifts, enters,
    gates enters calm reaches lifts rangedOf⟩
end MoulinUnaided.Engine.Witness
