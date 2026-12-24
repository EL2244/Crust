import Refine.Yedoma.Statement.Holds
/-! # The streams of attempts are named apart

In the model each attempt reads its masks under a label of its own, the name of its batch and its index. Here the code hashes these two values into the name
of the streams of an attempt. No claim says that two batches have different names, that the digest has no collision, or that positions inside the streams
differ, and no game reads these names. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open Refine.SeedEngine (digest)
open Common (Bytes)

/-- The name of the batch of an attempt, and the index under which requests name the attempt. -/
def Pool.Attempt.label (x : Pool.Attempt) : Bytes := bytes x.low.origin.rid.val ++ le 2 x.name.index
/-- **After new and any fair calls, a run names the streams of each attempt by the digest of its label.** Two attempts in the pool with one label have one index and one
name of a batch. If they also come from one pass, they are one attempt. -/
def StreamsApart : Prop := ∀ [Engine] E, Laws E → ∀ c h, Reached c h →
  (∀ i x y, h.pool.attempts[i]? = some x → h.pool.facts i = some y → y.streams = tagOf (digest "seed-engine/item" x.label)) ∧
  ∀ x ∈ h.pool.attempts, ∀ x' ∈ h.pool.attempts, x.label = x'.label →
    x.name.index = x'.name.index ∧ bytes x.low.origin.rid.val = bytes x'.low.origin.rid.val ∧ (x.name.batch = x'.name.batch → x = x')
end Refine.Yedoma
