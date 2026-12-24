import Refine.ChainRelay.Spec.Runs
import Rust.ChainRelay.Funs
/-!
# Rust values as values of the specification, and the laws on calls that leave the crate
-/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP chain_relay

def nats {ty : UScalarTy} (l : List (UScalar ty)) : List ℕ := l.map (·.val)
def toKind : wire.Kind → Spec.Kind
  | .Notarize => .notarize
  | .Nullify => .nullify
  | .Finalize => .finalize
def toSlot (x : wire.Slot) : Spec.Slot := ⟨x.view.val, toKind x.kind⟩
def toSubject (x : wire.Subject) : Spec.Subject := ⟨x.epoch.val, toSlot x.slot, x.len.val⟩
def toMessage : wire.Message → Spec.Message
  | .Announce subject frame digest => .announce subject.val frame.val digest.val
  | .Ask digest salt held => .ask digest.val salt.val held.val
  | .Fill digest parts => .fill digest.val parts.val
  | .Refuse digest => .refuse digest.val
def toShape (x : layout.Shape) : Spec.Shape := ⟨nats x.signers.val, x.part.val, x.head.val, x.tail.val⟩
def toLists (x : layout.Lists) : Spec.Lists := ⟨x.before.val, x.width.val, x.after.val, x.part.val, x.offset.val⟩
def toSettings (x : core.Settings) : Spec.Settings where
  grace := x.grace.nanos
  hold := x.hold.nanos
  timeout := x.timeout.nanos
  keep := x.keep.nanos
  keepLeast := x.keep_least.val
  keepMost := x.keep_most.val
  share := x.share.map fun y : core.num.niche_types.NonZeroU32Inner => y.val.val
  rate := x.rate.map fun y : core.num.niche_types.NonZeroU64Inner => y.val.val
  votes := x.votes.val
  announced := x.announced.val
  waiting := x.waiting.val
  replay := x.replay
def toAction : core.Action → Spec.Action
  | .Broadcast m => .broadcast m.val
  | .Send p m => .send p.val m.val
  | .Deliver p m => .deliver p.val m.val
  | .Replay p m => .replay p.val m.val
def toCounts (c : core.Counts) : Spec.Counts :=
  ⟨c.announced.val, c.whole.val, c.asked.val, c.filled.val, c.filled_bytes.val, c.refused.val, c.rebuilt.val,
    c.pulled.val, c.replayed.val, c.malformed.val⟩
def toKept (k : core.Kept) : Spec.Kept :=
  ⟨toSlot k.slot, k.digest.val, k.message.val, k.parts.val, k.part.val, k.digests.val.map (·.val), k.held.val,
    k.announce.val, k.first.nanos, k.at.nanos, nats k.taken.val, k.repeated, nats k.heard.val⟩
def toWaiting (x : core.Waiting) : Spec.Waiting :=
  ⟨x.peer.val, toSlot x.slot, x.digest.val, x.missing.val, x.ready.nanos, x.toss.val⟩
def toOffer (o : core.Offer) : Spec.Offer :=
  ⟨o.peer.val, o.subject.val, o.frame.val, o.digest.val, toShape o.shape, o.fresh, o.open.map (·.nanos), o.running,
    o.answer.map (·.val)⟩
def toWant (x : core.Want) : Spec.Want :=
  ⟨toSlot x.slot, x.offers.val.map toOffer, x.due.map (·.nanos), x.reach.val, nats x.asked.val, x.began.nanos,
    x.parked.map (·.val), x.given.val.map fun g => (g.1.val, g.2.nanos), nats x.gave.val⟩
/-- The code hashes a vote's part when it first needs the digest. -/
def toVote (C : Spec.Conf) (v : core.Vote) : Spec.Vote :=
  ⟨toSlot v.slot, v.message.val, v.subject.val, v.part.val, (v.digest.map (·.val)).getD (C.partDigest v.part.val),
    v.early, v.pinned.nanos⟩
def toPeer (C : Spec.Conf) (y : core.PeerState) : Spec.Peer :=
  ⟨y.blocked, y.votes.val.map (toVote C), y.announced.val.map toSlot, y.failed.val, y.since.val, y.asked.val,
    (y.turned.1.val, y.turned.2.val), y.heard.nanos, y.cycle.val, y.credit.val, y.mark.val⟩
def toGoal (x : U32 × wire.Slot) : ℕ × Spec.Slot := (x.1.val, toSlot x.2)
def toState {L H : Type} (C : Spec.Conf) (r : core.Relay L H) : Spec.State :=
  ⟨r.finalized.map (·.val), r.held.val.map toSlot, r.reached.val, r.owed.val, r.replay.map (·.nanos),
    r.kept.val.map toKept, r.waiting.val.map toWaiting, r.earned.val, r.free_at.nanos, r.cycle.val, r.outer.val,
    r.wants.val.map toWant, r.peers.val.map (toPeer C), r.step.val, r.turn.map (·.nanos),
    (r.goals.1.val.map toGoal, r.goals.2.val.map toGoal), r.actions.val.map toAction, toCounts r.counts⟩

/-- The result of arrange or restore on the input b. A borrowed result whose bytes differ from it counts as a copy. -/
def Ordered (b : Slice U8) (r : Option (alloc.borrow.Cow (Slice U8) (alloc.vec.Vec U8))) (x : Option (Option Spec.Bytes)) :
    Prop :=
  match r with
  | none => x = none
  | some (.Borrowed y) => x = some (if y.val = b.val then none else some y.val)
  | some (.Owned y) => x = some (some y.val)

/-- The calls of the trait Layout, for a committee of n, return on all inputs up to 2^50 bytes and compute ly. -/
structure Computes {L : Type} (I : layout.Layout L) (l : L) (n : Usize) (ly : Spec.Layout) : Prop where
  arrange : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.arrange l n b ⦃ r => Ordered b r (ly.arrange b.val) ⦄
  restore : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.restore l n b ⦃ r => Ordered b r (ly.restore b.val) ⦄
  frame : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.frame l n b ⦃ r => r.map (·.val) = ly.frame b.val ⦄
  shape : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.shape l n b ⦃ r => r.map toShape = ly.shape b.val ⦄
  part : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.part l b ⦃ r => r.map (·.val) = ly.part b.val ⦄

/-- The trait Hash gives the digest of the joined parts. In ext.rs it is Commonware's Hasher::hash, whose
documentation says so, with the length of its digest. -/
structure Hashes {H : Type} (I : ext.Hash H) (hash : Spec.Bytes → Spec.Bytes) (size : ℕ) : Prop where
  size : I.SIZE ⦃ x => x.val = size ⦄
  of : ∀ parts : Slice (Slice U8), I.of parts ⦃ d => d.val = hash (parts.val.map (·.val)).flatten ⦄

/-- ext::within gives the bytes of the part: a view into the whole where the part lies in it, and else a copy. -/
def Within [Ext] : Prop := ∀ whole part : Slice U8, ext.within whole part ⦃ r => r.val = part.val ⦄

/-- The fixed fields of a relay are those of C, and the calls that leave the crate keep their laws. -/
structure Fixed {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (settings : core.Settings) (l : L)
    (epoch : U64) (n : Usize) (me : Option U32) (payload : Usize) (seed : Array U8 32#usize) : Prop where
  words : System.Platform.numBits = 64
  fits : C.Fits
  layout : ∃ ly, Computes LI l n ly ∧ C.layout = ly.tested n.val
  hash : Hashes HI C.hash C.size
  settings : C.toSettings = toSettings settings
  epoch : C.epoch = epoch.val
  n : C.n = n.val
  me : C.me = me.map (·.val)
  payload : C.payload = payload.val
  seed : C.seed = seed.val

/-- The Rust relay r holds the configuration C and the state s. -/
structure Rep {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (r : core.Relay L H)
    (s : Spec.State) : Prop where
  fixed : Fixed LI HI C r.settings r.layout r.epoch r.n r.me r.payload r.seed
  state : toState C r = s

end Refine.ChainRelay
