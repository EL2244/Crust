import Refine.ChainDesk.Properties
import Refine.ChainStreams.Statement
import Refine.ChainBoard.Statement
import Rust.ChainDesk.Funs
/-! # The module desk of chain-prepared computes the rules that a node applies to its peers

The claims cover src/desk: announced blocks (heard.rs), held data, grants, receipts and deliveries (shelf.rs), requests
(room.rs), fragments in line (slots.rs), entries and signatures on roots (gate.rs) and the wanted streams (needs.rs). In
f x ⦃ r => P r ⦄ the call returns some r for which P r holds, so it neither panics nor overflows. Each call gives the whole
value of its function in Spec, on any announcement, request, entry or bytes of a peer. Properties.lean says what these
functions keep and ensure, and Truthful carries the truth of receipts to runs of the translated
calls. No claim speaks of a game, of time or of progress.

*Premises.* Words have 64 bits. Peers are compared by a linear order, == is equality and a clone is the peer. This was
read for Commonware's Ed25519 keys. Laws.lean proves it for Name of chain-links. Whole keys meet it only if their bytes fix the cached
field (Witness.cells); the like laws on their bytes are proved. The other keys of maps are numbers, digests and pairs of them. Sessions are formed and lists have at
most 128 members (Known), as Setup::new and service::start ensure. States are good, pieces are shorter than 2^32 bytes,
and counts lie below the caps of Small. Hashes and ML-DSA return as in Refine.ChainBoard, whose theorem real meets this
premise. The bound on a fragment is any function that returns for 4 to 128 parties and pieces below 2^32 bytes, the range
in which max_fragment (src/coding.rs) does not panic. That true fragments fit it, and that the committee of a piece stays
while its shards are gathered, is not claimed.
*Outside.* The actor, which makes the calls, sends, stores, signs and runs the jobs, with its tests of digests, its
grants for the member's own heads, parts and bundle, its timing of receipts and repeats, and its handling of tables and
keys; the codec; the erasure code; the feature mocks; the compiler, the translators and the models of the library. -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map (BTreeMap)
open Rust (bytes)

/-- The order, the equality and the clone of peers. -/
structure Peers {P : Type} [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P) : Prop extends Lawful c o where
  eq : ∀ p q, o.eqInst.partialEqInst.eq p q = .ok (decide (p = q))
  ne : ∀ p q, o.eqInst.partialEqInst.ne p q = .ok (decide (p ≠ q))

/-! ## Rust values as values of the specification -/
section
variable {P S : Type}
abbrev Digest := Array U8 48#usize
def toKey {ty : UScalarTy} (k : UScalar ty × UScalar ty × Digest) : ℕ ×ₗ ℕ ×ₗ Common.Bytes :=
  toLex (k.1.val, toLex (k.2.1.val, bytes k.2.2.val))
def toComing (x : service.Coming P) : Coming P := ⟨x.setup.val, roots x.roots, x.names.val.val⟩
def toChain (H : Calls) (c : desk.Chain P) : Chain P :=
  ⟨c.height.val, c.session.map fun s => (s.setup.val, session H s), c.names.val.val, c.voters.val.val,
    read (·.val) toComing c.named⟩
def toSeen (s : desk.heard.Seen) : Seen := ⟨read (·.val) (·.val) s.voters, s.lacks, s.asked⟩
def toHeard (h : desk.heard.Heard P) : Heard P :=
  ⟨read toKey toSeen h.seen, read (·.val) (·.val) h.told, read id (·.val.map fun x => (toKey x.1, x.2.val)) h.early,
    h.length.val, h.largest.val⟩
def toPiece (x : desk.shelf.Piece) : Piece := ⟨bytes x.data.val, x.at.val, x.fragment.map (bytes ·.val)⟩
def toShelf (s : desk.shelf.Shelf P) : Spec.Shelf P :=
  ⟨read toName toPiece s.pieces, read toName (fun x => (parties x.1, x.2.val)) s.open,
    s.voted.items.map fun x => (bytes x.1.val, x.2.val.val), read toKey id s.bundles, s.turn.val, toStreams s.streams⟩
def toTest (t : desk.shelf.Unbundle) : Test :=
  ⟨toKey t.key, t.turn.val, bytes t.bundle.val, bytes t.signed.val, parties t.owed, t.most.val, t.size.val⟩
def toParts (v : alloc.vec.Vec (Digest × Slice U8)) : List (Common.Bytes × Common.Bytes) :=
  v.val.map fun x => (bytes x.1.val, bytes x.2.val)
def toHeld (v : alloc.vec.Vec (U16 × Slice U8 × Slice U8)) : List (ℕ × Common.Bytes × Common.Bytes) :=
  v.val.map fun x => (x.1.val, bytes x.2.1.val, bytes x.2.2.val)
def toReply : desk.shelf.Reply → Reply
  | .Nothing => .nothing
  | .Receipt e waits => .receipt (entry e) waits
  | .Show p parts => .shows (post p) (parts.val.map (bytes ·.val))
def toDelivery : desk.shelf.Delivery → Delivery
  | .Waits => .waits | .Lapsed => .lapsed | .Due v => .due (toHeld v)
def toRoom (r : desk.room.Room P) : Room P :=
  ⟨r.me, read id (read toName fun x => (toAsked x.1, x.2.val)) r.parked, read byLane toName r.coding, r.turn.val⟩
def toCode (j : desk.room.Code P) : Spec.Code P := ⟨j.peer, toName j.piece, j.n.val, j.k.val, bytes j.data.val, j.turn.val⟩
/-- Room, shelf and what is to be done read as d. -/
def Reads (r : desk.room.Room P) (s : desk.shelf.Shelf P) (out : desk.room.Out P) (d : Desk P) : Prop :=
  toRoom r = d.room ∧ toShelf s = d.shelf ∧ SaysTo out.sends d.sends ∧ out.jobs.val.map toCode = d.jobs
def toShard (j : desk.slots.Shard P S) : Shard P S :=
  ⟨j.peer, toName j.name, j.shards, j.slot.val, j.n.val, j.k.val, bytes j.bytes.val⟩
def toSlots (s : desk.slots.Slots P S) : Slots P S :=
  ⟨read toName (fun x => (x.1.val, x.2)) s.shards, s.made.val, s.arrived.val.map fun x => (x.1, toName x.2.1, bytes x.2.2.val)⟩
def toGate (g : desk.gate.Gate P) : Gate P :=
  ⟨read (fun k => toLex (k.1.val, k.2.val)) (bytes ·.val) g.vouches, read byLane (·.val) g.tried⟩
def toVerdict : desk.gate.Verdict → Verdict | .Refused => .refused | .Pooled => .pooled | .Tested => .tested
abbrev Closed := alloc.collections.vec_deque.VecDeque (U16 × alloc.sync.Arc (alloc.vec.Vec (Option board.Place))) Global

/-- The session is formed, set-ups are in range, lists have at most 128 members, and heights have room. -/
structure Known (c : desk.Chain P) : Prop where
  session : ∀ s ∈ c.session, Formed s
  lists : c.names.val.length ≤ 128 ∧ c.voters.val.length ≤ 128
  named : ∀ x ∈ c.named.items, SetupOk x.2.setup.val ∧ x.2.names.val.length ≤ 128
  height : c.height.val + 2 < 2 ^ 64
def Party (j : U16) : Prop := 1 ≤ j.val ∧ j.val ≤ 128
def Short (b : Slice U8) : Prop := b.length < 2 ^ 32
end
def Spec.Heard.Small {P : Type} (h : Heard P) : Prop := h.seen.length + h.early.length < 2 ^ 50
def Spec.Shelf.Small {P : Type} (s : Spec.Shelf P) : Prop :=
  s.pieces.length + s.readers.length < 2 ^ 50 ∧ s.streams.entries < 2 ^ 60 ∧ s.streams.ticks < 2 ^ 40 ∧ s.turn < 2 ^ 63
def Spec.Room.Small {P : Type} (r : Room P) : Prop := r.parked.length < 2 ^ 40 ∧ ∀ x ∈ r.parked, ∀ y ∈ x.2, y.2.2 < 2 ^ 63

section
variable [Ext] (H : Calls) {P : Type} [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P)

/-! ## The calls -/
def Heards : Prop :=
  (∀ length largest, desk.heard.Heard.new c o length largest ⦃ h => toHeard h = ⟨[], [], [], length.val, largest.val⟩ ⦄) ∧
  ∀ h ch, Known ch → (toHeard h).Good ch.voters.val.length → (toHeard h).Small →
    (∀ p x size, desk.heard.Heard.have c o h ch p x size ⦃ r =>
      (toHeard r.2, r.1) = (toHeard h).have (toChain H ch) p (toKey x) size.val ⦄) ∧
    (∀ x, desk.heard.Heard.voted c o h x ⦃ r => toHeard r = (toHeard h).voted (toKey x) ⦄) ∧
    (∀ x, desk.heard.Heard.taken c o h x ⦃ r => (toHeard r.2, r.1) = (toHeard h).taken (toKey x) ⦄) ∧
    (∀ x b, desk.heard.Heard.held c o h x b ⦃ r => (toHeard r.2, r.1) = (toHeard h).held (toKey x) b ⦄) ∧
    (∀ height, desk.heard.Heard.finalized c o h height ⦃ r => toHeard r = (toHeard h).finalized height.val ⦄) ∧
    ((toHeard h).seen = [] → desk.heard.Heard.begin c o h ch ⦃ r =>
      (toHeard r.2, r.1.1, r.1.2.val.map toKey) = (toHeard h).begin (toChain H ch) ⦄)

/-- The calls that read the shelf. -/
def Lookups : Prop := ∀ B s, (toShelf s).Good B →
  (∀ n, desk.shelf.Shelf.holds c o s n ⦃ b => b = true ↔ (toShelf s).Holds (toName n) ⦄ ∧
    desk.shelf.Shelf.data c o s n ⦃ r => r.map (bytes ·.val) = (toShelf s).bytes (toName n) ⦄ ∧
    desk.shelf.Shelf.uncoded c o s n ⦃ b => b = true ↔ (toShelf s).Uncoded (toName n) ⦄ ∧
    desk.shelf.Shelf.offer c o s n ⦃ r => r.1.map (bytes ·.val) = (toShelf s).bytes (toName n).piece ∧
      r.2.map (bytes ·.val) = (toShelf s).ready (toName n) ⦄) ∧
  (∀ ch n, Known ch →
    desk.shelf.Shelf.committee c o s ch n ⦃ r => r.map (fun x => (x.1.val, x.2.val.val)) = (toShelf s).committee (toChain H ch) (toName n) ⦄ ∧
    desk.shelf.Shelf.knows c o s ch n ⦃ b => b = true ↔ (toShelf s).Knows (toChain H ch) (toName n) ⦄ ∧
    ∀ p, desk.shelf.Shelf.allowed c o s ch p n ⦃ b => b = true ↔ (toShelf s).Allowed (toChain H ch) p (toName n) ⦄) ∧
  ∀ st, SetupOk st →
    (∀ p, desk.shelf.Shelf.head c o s st p ⦃ r => r.map (bytes ·.val) = (toShelf s).head st (post p) ⦄) ∧
    (∀ p j, Party j → desk.shelf.Shelf.part c o s st p j ⦃ r => (toShelf s).part st (H.part []) (post p) j.val =
      (match r with | .Ok b => Except.ok (bytes b.val) | .Err n => Except.error (n.map toName)) ⦄) ∧
    ∀ (counted : Slice (Option board.Place)) j age, counted.length ≤ 128 → Party j → desk.shelf.Shelf.deliver c o s st counted j age ⦃ r =>
      toDelivery r = (toShelf s).deliver st (H.part []) (places counted.val) j.val age.val ⦄

/-- The shelf reads as t, which is good. -/
def Is (B : ℕ) (s : desk.shelf.Shelf P) (t : Spec.Shelf P) : Prop := toShelf s = t ∧ t.Good B

/-- The calls that change the shelf, the test of a bundle, and the oldest closed round. -/
def Changes : Prop :=
  desk.shelf.Shelf.new c o ⦃ s => ∀ B, Is B s {} ⦄ ∧
  (∀ B s, (toShelf s).Good B → (toShelf s).Small →
    (∀ n S round, desk.shelf.Shelf.grant c o s n S round ⦃ r => Is B r ((toShelf s).grant (toName n) (parties S) round.val) ⦄) ∧
    (∀ epoch, desk.shelf.Shelf.close c o s epoch ⦃ r => Is B r ((toShelf s).close epoch.val) ⦄) ∧
    (∀ n b since, Short b → desk.shelf.Shelf.put c o s n b since ⦃ r => Is B r ((toShelf s).put (toName n) (bytes b.val) since.val) ⦄) ∧
    (∀ n b, Short b → desk.shelf.Shelf.fragment c o s n b ⦃ r => Is B r ((toShelf s).fragment (toName n) (bytes b.val)) ⦄) ∧
    (∀ voters height d b, voters.val.length ≤ 128 → Short b → desk.shelf.Shelf.vote c o s voters height d b ⦃ r =>
      Is B r ((toShelf s).vote voters.val.val height.val (bytes d.val) (bytes b.val)) ⦄) ∧
    (∀ key turn (parts : Option (alloc.vec.Vec (Digest × Slice U8))), (∀ v ∈ parts, ∀ x ∈ v.val, Short x.2) →
      let y := (toShelf s).unbundled (toKey key) turn.val (parts.map toParts)
      desk.shelf.Shelf.unbundled c o s key turn parts ⦃ r => Is B r.2 y.1 ∧ r.1 = y.2 ⦄) ∧
    ∀ x, Formed x →
      (∀ height me working, Party me → (x.closed.isSome → 1 ≤ x.round.val) → desk.shelf.Shelf.finalized c o s x height me working ⦃ r =>
        Is B r ((toShelf s).finalized x.setup.val (session H x) height.val me.val (working.map (·.val))) ⦄) ∧
      ∀ me, let y := (toShelf s).reply x.setup.val (H.part []) (session H x) me.val
        desk.shelf.Shelf.reply c o s x me ⦃ r => Is B r.2 y.1 ∧ toReply r.1.1 = y.2.1 ∧ r.1.2.val.map toTest = y.2.2 ⦄) ∧
  (∀ t, desk.shelf.Unbundle.run t ⦃ r => ∀ l, r.map toParts = some l ↔
    ∃ parts : List Common.Bytes, (toTest t).Passes H.part (parts.map nums) ∧
      l = parts.map fun b => (List.ofFn (H.part (nums b)), b) ⦄) ∧
  ∀ (closed : Closed) round, desk.shelf.due closed round ⦃ r =>
    r.2.items.map (fun x => (x.1.val, x.2)) = Spec.due (closed.items.map fun x => (x.1.val, x.2)) round.val ∧
      r.1 = r.2.items.head? ⦄

def Rooms : Prop :=
  (∀ me, desk.room.Room.new c o me ⦃ r => toRoom r = { me } ⦄) ∧ desk.room.Out.new P ⦃ out => out.sends.val = [] ∧ out.jobs.val = [] ⦄ ∧
  ∀ B r s ch, Known ch → (toRoom r).Good → (toRoom r).Small → (toShelf s).Good B → (toShelf s).Small →
    let Gives (r' : desk.room.Room P) (s' : desk.shelf.Shelf P) (out : desk.room.Out P) (d : Desk P) :=
      Reads r' s' out d ∧ d.room.Good ∧ d.shelf.Good B
    let d : Desk P := { room := toRoom r, shelf := toShelf s }
    (∀ p n a (since now : U64) out sends jobs, since.val < 2 ^ 63 → Reads r s out { d with sends, jobs } →
      sends.length + jobs.length < 2 ^ 60 → desk.room.Room.want c o r s ch (p, n) (a, since, now) out ⦃ x => Gives x.1 x.2.1 x.2.2
        (Desk.want { d with sends, jobs } (toChain H ch) p (toName n) (toAsked a) since.val now.val) ⦄) ∧
    (∀ p n b turn now, Short b → desk.room.Room.made c o r s ch (p, n, b) (turn, now) ⦃ x =>
      Gives x.2.1 x.2.2 x.1 (d.made (toChain H ch) p (toName n) (bytes b.val) turn.val now.val) ⦄) ∧
    (∀ now, desk.room.Room.retry c o r s ch now ⦃ x => Gives x.2.1 x.2.2 x.1 (d.retry (toChain H ch) now.val) ⦄) ∧
    (r.coding.items.length < 2 ^ 60 → r.turn.val < 2 ^ 63 → desk.room.Room.close c o r ⦃ x => toRoom x = (toRoom r).close ⦄)

def Lines : Prop := ∀ (S : Type) (z : core.default.Default S) fresh, z.default = .ok fresh →
  desk.slots.Slots.new c o z ⦃ s => toSlots s = {} ⦄ ∧
  ∀ s, Rises (toSlots s).shards → (toSlots s).shards.length + (toSlots s).arrived.length < 2 ^ 60 →
    (∀ n, desk.slots.Slots.seeks c o z s n ⦃ b => b = (look (toSlots s).shards (toName n)).isSome ⦄) ∧
    (∀ p n b, desk.slots.Slots.arrive c o z s p n b ⦃ r =>
      toSlots r = { toSlots s with arrived := (toSlots s).arrived ++ [(p, toName n, bytes b.val)] } ⦄) ∧
    desk.slots.Slots.close c o z s ⦃ r => toSlots r = (toSlots s).close ⦄ ∧
    (∀ n slot x, desk.slots.Slots.back c o z s n slot x ⦃ r => toSlots r = (toSlots s).back (toName n) slot.val x ⦄) ∧
    (∀ w, w.items.length < 2 ^ 60 → s.made.val < 2 ^ 63 → desk.slots.Slots.seek c o z s w ⦃ r => toSlots r = (toSlots s).seek fresh (toWanted w) ⦄) ∧
    ∀ B sh ch, Known ch → (toShelf sh).Good B → desk.slots.Slots.decode c o z s sh ch ⦃ r =>
      (toSlots r.2, r.1.val.map toShard) = (toSlots s).decode (toShelf sh) (toChain H ch) ⦄

def Gates : Prop :=
  (∀ step, desk.gate.vouches step ⦃ b => b = true ↔ Vouches step.val ⦄) ∧
  (∀ st step j signed, ChainBoard.SetUp st → Short signed → desk.gate.listed st step j signed ⦃ b =>
    b = true ↔ Listed H.toCalls st step.val j.val (bytes signed.val) ⦄) ∧
  (∀ pool e, desk.gate.pooled pool e ⦃ b => b = true ↔ ∃ x ∈ pool.val, (entry x).place = (entry e).place ⦄) ∧
  desk.gate.Gate.new c o ⦃ g => toGate g = {} ⦄ ∧
  ∀ g, Rises (toGate g).vouches → Rises (toGate g).tried → (toGate g).vouches.length < 2 ^ 60 →
    let Stays (g' : desk.gate.Gate P) (t : Spec.Gate P) := toGate g' = t ∧ Rises t.vouches ∧ Rises t.tried
    desk.gate.Gate.clear c o g ⦃ r => toGate r = {} ⦄ ∧
    (∀ step j b, desk.gate.Gate.own c o g step j b ⦃ r => Stays r ((toGate g).own step.val j.val (bytes b.val)) ⦄) ∧
    (∀ ch p b now, Known ch → Short b → let y := (toGate g).vouch H.toCalls (toChain H ch) p (bytes b.val) now.val
      desk.gate.Gate.vouch c o g ch p b now ⦃ r => Stays r.2 y.1 ∧ r.1 = y.2 ⦄) ∧
    (∀ ch pool p e now, Known ch → desk.gate.Gate.admits c o g ch pool p e now ⦃ b =>
      b = true ↔ (toGate g).Admits (toChain H ch) (pool.val.map entry) p (entry e) now.val ⦄) ∧
    (∀ x p e now, Formed x → let y := (toGate g).judge (session H x) p (entry e) now.val
      desk.gate.Gate.judge c o g x p e now ⦃ r => Stays r.2 y.1 ∧ toVerdict r.1 = y.2 ⦄) ∧
    ∀ step own t, desk.gate.Gate.quorum c o g step own t ⦃ r =>
      r.map toHeld = (toGate g).quorum step.val (own.map (bytes ·.val)) t.val ⦄

/-- Parts and tables lie below 2^32 bytes, which the test of service::start on the largest table gives, and posts in the
pool name parties, since they passed Session::awaits. -/
def Wants : Prop := ∀ (F : Type) (i : core.ops.function.Fn F (Usize × Usize) Usize) (f : F) (g : ℕ → ℕ → ℕ),
  (∀ n most : Usize, 4 ≤ n.val → n.val ≤ 128 → most.val < 2 ^ 32 → i.call f (n, most) ⦃ x => x.val = g n.val most.val ⦄) →
  (∀ me, desk.needs.Needs.new c o i me f ⦃ w => w.me = me ∧ w.fragment = f ∧ toWanted w.wanted = [] ⦄) ∧
  ∀ B w s, w.fragment = f → Rises (toWanted w.wanted) → (toShelf s).Good B →
    let Adds (w' : desk.needs.Needs P F) (needs : List (Need P)) := w'.me = w.me ∧ w'.fragment = f ∧
      toWanted w'.wanted = Spec.gather w.me (toWanted w.wanted) needs ∧ Rises (toWanted w'.wanted)
    (∀ (T U : Type) ch (ready : BTreeMap U64 T Global) (tables : BTreeMap Digest U Global), Known ch →
      Rises (read (·.val) id ready) → Rises (read (bytes ·.val) id tables) →
      (∀ x ∈ ch.named.items, x.2.roots.size.val + 4 + 6753 * 128 < 2 ^ 32) →
      desk.needs.Needs.roots c o i w s ch ready tables ⦃ r => Adds r (rootNeeds g (toShelf s) (toChain H ch)
        (fun e => ∃ x ∈ ready.items, x.1.val = e) fun d => ∃ x ∈ tables.items, dig x.1 = d) ⦄) ∧
    (∀ ch h, Known ch → (toHeard h).Good ch.voters.val.length →
      desk.needs.Needs.blocks c o i w ch h ⦃ r => Adds r (blockNeeds g (toChain H ch) (toHeard h)) ⦄) ∧
    ∀ (names : Slice P) x me working (closed : Closed) (pool : Slice board.Entry), Formed x →
      (∀ step, maxPart x.setup.val step < 2 ^ 32) → closed.items.length < 2 ^ 60 → (∀ y ∈ closed.items, y.2.val.length ≤ 128) →
      (∀ r j p b, .Post r j p b ∈ pool.val → Party j) →
      desk.needs.Needs.session c o i w (s, names, x) (me, working) closed pool ⦃ r => Adds r (sessionNeeds g (toShelf s) names.val
        x.setup.val (H.part []) me.val (session H x) (working.map (·.val))
        (closed.items.map fun y => (y.1.val, places y.2.val.val)) (pool.val.map entry)) ⦄

/-! ## Receipts on runs of the code -/
/-- The states of member me in a session with the set-up st, as the translated calls make them: the board, the shelf
and the tests that have begun, also in earlier sessions. The actor puts heads, parts and bundles under their digests.
Requests and streams change the streams alone (Spec.Requests). -/
inductive Ran (hash : ℕ → List ℕ → ChainBoard.Spec.Dig) (B : ℕ) (st : varve.setup.Setup) (me : U16) :
    board.Session → desk.shelf.Shelf P → List desk.shelf.Unbundle → Prop
  | opens {x s ts h w s'} : (toShelf s).Good B → (toShelf s).Small → (toShelf s).Sound hash → (∀ t ∈ ts, t.turn ≤ s.turn) →
      Formed x → x.setup.val = st → x.since = h → x.stage = .Posts → x.closed = none →
      desk.shelf.Shelf.finalized c o s x h me w = .ok s' → Ran hash B st me x s' ts
  | final {x x' s ts h w s'} : Ran hash B st me x s ts → (toShelf s).Small → Formed x' → x'.setup.val = st →
      1 ≤ x'.round.val → Next (session H x) (session H x') → desk.shelf.Shelf.finalized c o s x' h me w = .ok s' →
      Ran hash B st me x' s' ts
  | close {x s ts e s'} : Ran hash B st me x s ts → (toShelf s).Small → desk.shelf.Shelf.close c o s e = .ok s' →
      Ran hash B st me x s' ts
  | put {x s ts n b since s'} : Ran hash B st me x s ts → (toShelf s).Small → Short b → Named hash (toName n) (bytes b.val) →
      desk.shelf.Shelf.put c o s n b since = .ok s' → Ran hash B st me x s' ts
  | grant {x s ts n S r s'} : Ran hash B st me x s ts → (toShelf s).Small → desk.shelf.Shelf.grant c o s n S r = .ok s' →
      Ran hash B st me x s' ts
  | vote {x s ts v h d b s'} : Ran hash B st me x s ts → (toShelf s).Small → v.val.length ≤ 128 → Short b →
      desk.shelf.Shelf.vote c o s v h d b = .ok s' → Ran hash B st me x s' ts
  | fragment {x s ts n b s'} : Ran hash B st me x s ts → (toShelf s).Small → Short b →
      desk.shelf.Shelf.fragment c o s n b = .ok s' → Ran hash B st me x s' ts
  | streams {x s ts s'} : Ran hash B st me x s ts → toShelf s' = { toShelf s with streams := toStreams s'.streams } →
      (toStreams s'.streams).Good B → Ran hash B st me x s' ts
  | reply {x s ts r} : Ran hash B st me x s ts → (toShelf s).Small → desk.shelf.Shelf.reply c o s x me = .ok r →
      Ran hash B st me x r.2 (ts ++ r.1.2.val)
  | tested {x s ts t parts r} : Ran hash B st me x s ts → (toShelf s).Small → t ∈ ts → desk.shelf.Unbundle.run t = .ok parts →
      desk.shelf.Shelf.unbundled c o s t.key t.turn parts = .ok r → Ran hash B st me x r.2 ts

/-- **Receipts are true.** Each such state meets the premises under which the next session opens, but for the caps. A receipt that the code
makes in it names only what the node then holds under its digests, on each board of the same round and stage. Spec.Honest
leads from such receipts to the premise Truthful of Refine.ChainBoard. -/
def Truthful : Prop := ∀ hash B st me x s ts, hash 1 = H.part → Party me → Ran H c o hash B st me x s ts →
  ((toShelf s).Good B ∧ (toShelf s).Sound hash ∧ ∀ t ∈ ts, t.turn ≤ s.turn) ∧
  ((toShelf s).Small → ∀ e waits jobs s', desk.shelf.Shelf.reply c o s x me = .ok ((.Receipt e waits, jobs), s') →
    ∀ later, Relation.ReflTransGen Next (session H x) later → later.round = x.round.val →
      later.stage = ChainBoard.stage x.stage → (toShelf s).Backs st (H.part []) later (entry e))
end

/-- **The refinement.** -/
def Refines : Prop := Words64 → ∀ [Ext] (H : Calls), CallsAre H →
  ∀ (P : Type) [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P), Peers c o →
    (∀ (names : Slice P) p, names.length ≤ 128 → desk.place o names p ⦃ r => r.map (·.val) = place names.val p ⦄) ∧
    Heards H c o ∧ Lookups H c o ∧ Changes H c o ∧ Rooms H c o ∧ Lines H c o ∧ Gates H c o ∧ Wants H c o ∧ Truthful H c o

def Claim : Prop := Refines ∧ Ensured

end Refine.ChainDesk
