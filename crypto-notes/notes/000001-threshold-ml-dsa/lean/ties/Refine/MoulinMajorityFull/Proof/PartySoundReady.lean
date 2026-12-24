import Refine.MoulinMajorityFull.Proof.LinkIs
import Refine.MoulinMajorityFull.Proof.OnlineIs
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Types.Batch
/-! # What a ready batch of the code holds of the game's batch

A ready batch holds its attempts and the base of its link, from which each signing session takes its parties, keys and
transcript. -/
open Refine.MoulinMajorityFull.Online _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common Aeneas Aeneas.Std moulin_majority_full
namespace SoundReady
variable {G : Setup}

/-- The base b of a link holds what the run H holds: the quorum of its task (group), the place of its party, the run
identifier (sid) and the hash of the transcript. If H is a party's run and no replay, b also holds each nonempty pair
key of H at the place of the other party. -/
structure BaseAt (b : link.Base) (H : Here G) : Prop where
  (group : QuorumIs b.quorum.val H.l.task)
  (place : partyOfPlace H.l.task b.place.val = some H.l.party)
  (keys : ¬ H.bare → ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party → H.keys j ≠ [] →
    blockAt 64 p (bytes b.keys.val.val) = H.keys j)
  (sid : bytes b.rid.val = H.l.sid)
  (digest : bytes b.digest.val = H.l.digest)

/-- The attempts of the ready batch stand for the game's ready batch pool with some output shares, and its base is that of
the run H. -/
def BatchView (rb : batch.Ready) (H : Here G) (pool : ReadyBatch) : Prop :=
  (∃ keep z, AttemptsIs rb.attempts pool (G.params H.l.task.committee) (some keep) z) ∧ BaseAt rb.base H

/-- What a signing session needs of the run H of an ended batch. The setup and the task are valid, H is no replay, its
round number is 2 or more, and its party is one of at most 128 parties of the task. The task is no key generation, is
not packed and has no new parties. Each pair key has 64 bytes, and the counts of the task and the length of a
disclosure fit a word. -/
structure TaskAt (H : Here G) : Prop where
  (ok : G.Ok)
  (bare : H.bare = false)
  (n2 : 2 ≤ H.l.n)
  (tok : H.l.task.Ok)
  (np : NewPoints H.l.task)
  (small : Small H.l.task)
  (old : H.l.party ∈ H.l.task.parties)
  (notMake : ¬ (H.l.task matches .keygen _))
  (keys64 : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
  (shows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (noNew : H.l.task.receiverList = [])
  (size : H.l.task.partyList.length ≤ 128)
  (k0 : H.l.task.slots = 0)

/-- The ready batch stands for the game's batch that ended at H with the output shares keep and the ready batch pool:
TaskAt and BaseAt hold, the attempts stand for pool and keep, and each attempt that is left has a number below 32. -/
def ReadyIs (rb : batch.Ready) (H : Here G) (keep : OutputShares) (pool : ReadyBatch) : Prop :=
  TaskAt H ∧ (∃ z, AttemptsIs rb.attempts pool (G.params H.l.task.committee) (some keep) z) ∧ BaseAt rb.base H ∧
    ∀ τ, (pool.image τ).isSome → τ < 32

def onlineHere (X : Tables) (H : Here G) (ts msg : Bytes) : Here G :=
  let dg : Bytes := List.ofFn (X.call (.hash (encode (label "sign" :: [H.l.digest, ts, msg]))))
  { H with l := { H.l with runBelow := .inr 0, digest := dg, start := H.l.n, attempts := ts.tail.length, live := 0, picks := [] } }
end SoundReady
end Refine.MoulinMajorityFull
