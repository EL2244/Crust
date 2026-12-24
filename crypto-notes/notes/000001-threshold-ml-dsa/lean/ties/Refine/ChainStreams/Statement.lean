import Refine.ChainStreams.Properties
import Rust.ChainStreams.Funs
import Rust.Std.Bytes
/-! # The module streams of chain-prepared computes the streams of specs/simplex-prepared.md

Refines says that each call of Streams, the functions waits and lane, and the filing of shards return and give the whole
value of Spec: the messages, the whole stream and the new state. OfCode Agrees says the same of each sequence of calls
from Streams::new. The other claims are properties of such runs of the translated calls, in the words of section 5 of
specs/simplex-prepared.md. No claim speaks of a game, of time on a network or of progress. These rules stand in
Spec alone: the order among repeats, the leave to draw again, the turns at it and its one budget for each call, when marks go, what
later calls leave of a mark, how calls other than a tick set the wait, which chunks set heard, and that no call lowers heard. The window is not always full: room that a late chunk frees under the name of a
stream that has opened again is filled at the next request.

*Premises.* Words have 64 bits. Peers are compared by a linear order, and a clone of a peer is the peer. This was read
for Commonware's Ed25519 keys, which compare their bytes. ChainDesk/Laws.lean proves it for Name of chain-links. Whole keys meet it only if their bytes
fix the cached field, which cmp skips (ChainDesk.Witness.cells); the like laws on their bytes are proved. The other keys are numbers, arrays of bytes and pairs of these. A chunk has at most 64 KiB and
a place below 2^32, as Message::read_cfg ensures, and is else free. Bounds of streams and lengths of pieces lie below
2^32, which follows from the plan and is not tested here. A run has fewer than 2^40 ticks, and its lists of wanted
streams have fewer than 2^59 entries in all (for one call: 2^60 entries, and as many marks in a lane). The shards of a piece are filed under one f.
*Outside.* The actor that makes the calls, the codec of messages, Commonware's erasure code (src/coding.rs), the
compiler, the translators, the success of allocation and the models of Rust's library and of Bytes. -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Spec
open Common (Bytes)
open alloc.collections.btree.map (BTreeMap)

def Words64 : Prop := Usize.max = 2 ^ 64 - 1

/-! ## Rust values as values of the specification -/
abbrev RName := U8 × Array U8 48#usize
abbrev RAsked := U32 × U8 × U8
/-- The entries of a map. -/
def read {K V K' V' : Type} (f : K → K') (g : V → V') (m : BTreeMap K V Global) : List (K' × V') :=
  m.items.map fun x => (f x.1, g x.2)
def toName (n : RName) : Name := toLex (n.1.val, Rust.bytes n.2.val)
def toAsked (a : RAsked) : Asked := ⟨a.1.val, a.2.1.val, a.2.2.val⟩
/-- Streams send requests and chunks alone. -/
def toMessage : streams.Message → Option Message
  | .Want n place count again => some (.want (toName n) (toAsked (place, count, again)))
  | .Chunk n total place b => some (.chunk (toName n) total.val place.val (Rust.bytes b.val))
  | _ => none
def toStream (s : streams.Stream) : Stream where
  order := s.order.val
  most := s.most.val
  held := Rust.bytes s.held.val
  ahead := read (·.val) (fun x => (x.1.val, Rust.bytes x.2.val)) s.ahead
  upTo := s.open.map (·.val)
  repeated := s.repeated.map (·.val)
  again := (s.again.1.val, s.again.2.val)
  asked := s.asked.val
  sent := (s.sent.1.val, s.sent.2.val)
  since := s.since.val
  misses := s.misses.val
  leave := s.leave.val
  yields := s.yields
  done := s.done
def toLane (l : streams.Lane) : Lane :=
  ⟨read toName toStream l.streams, read toName (fun x => (x.1.val, x.2.1.val, x.2.2.val)) l.stale, l.heard.val,
    l.came.val, l.wait.val, l.ended.val⟩
def byLane {P : Type} (k : P × U8) : P ×ₗ ℕ := toLex (k.1, k.2.val)
def byName {P : Type} (k : P × RName) : P ×ₗ Name := toLex (k.1, toName k.2)
def toStreams {P : Type} (s : streams.Streams P) : Streams P :=
  ⟨read byLane toLane s.lanes, read byName (·.val) s.served, read id (·.val) s.spent, read id (·.val) s.busy,
    s.ticks.val, s.window.val⟩
def toWanted {P : Type} (w : BTreeMap (P × RName) (U64 × Usize) Global) : Wanted P :=
  read byName (fun x => (x.1.val, x.2.val)) w
/-- The vector v holds the messages l. -/
def Says (v : alloc.vec.Vec streams.Message) (l : List Message) : Prop := v.val.map toMessage = l.map some
def SaysTo {P : Type} (v : alloc.vec.Vec (P × streams.Message)) (l : List (P × Message)) : Prop :=
  v.val.map (fun x => (x.1, toMessage x.2)) = l.map fun x => (x.1, some x.2)
def toWhole (w : Option (alloc.vec.Vec U8)) : Option Bytes := w.map (Rust.bytes ·.val)

/-- The order and the clone of peers. -/
structure Lawful {P : Type} [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P) : Prop where
  clone : ∀ p, c.clone p = .ok p
  cmp : ∀ p q, o.cmp p q = .ok (compare p q)

/-! ## Calls of the code -/
section
variable {P : Type} [LinearOrder P]
/-- The calls of the code. The test that forget takes is any function of names. -/
inductive Code (P : Type)
  | keep (wanted : BTreeMap (P × RName) (U64 × Usize) Global)
  | tick
  | take (peer : P) (n : RName) (total place : Usize) (bytes : Slice U8)
  | serve (peer : P) (n : RName) (data : bytes.bytes.Bytes) (asked : RAsked)
  | forget (held : Name → Bool)
  | renew (n : RName)
  | close
def toCall : Code P → Call P
  | .keep w => .keep (toWanted w)
  | .tick => .tick
  | .take p n total place b => .take p (toName n) total.val place.val (Rust.bytes b.val)
  | .serve p n d a => .serve p (toName n) (Rust.bytes d.val) (toAsked a)
  | .forget held => .forget held
  | .renew n => .renew (toName n)
  | .close => .close
/-- A function of names as a closure. -/
def test : core.ops.function.Fn (Name → Bool) RName Bool where
  FnMutInst := { FnOnceInst := ⟨fun f n => .ok (f (toName n))⟩, call_mut := fun f n => .ok (f (toName n), f) }
  call := fun f n => .ok (f (toName n))
/-- What the code gives, with messages that are no request or chunk read as none. -/
abbrev Gives (P : Type) := List (P × Option Message) × Option Bytes
def Spec.Out.gives (x : Out P) : Gives P := (x.1.map fun m => (m.1, some m.2), x.2)
variable (c : core.clone.Clone P) (o : core.cmp.Ord P)
/-- One translated call. -/
def call (s : streams.Streams P) : Code P → Result (Gives P × streams.Streams P)
  | .keep w => do let (v, s) ← streams.Streams.keep c o s w; .ok ((v.val.map fun x => (x.1, toMessage x.2), none), s)
  | .tick => do let (v, s) ← streams.Streams.tick c o s; .ok ((v.val.map fun x => (x.1, toMessage x.2), none), s)
  | .take p n total place b => do
    let ((v, w), s) ← streams.Streams.take c o s p n total place b
    .ok ((v.val.map fun x => (p, toMessage x), toWhole w), s)
  | .serve p n d a => do let (v, s) ← streams.Streams.serve c o s p n d a; .ok ((v.val.map fun x => (p, toMessage x), none), s)
  | .forget held => do let s ← streams.Streams.forget c o test s held; .ok (([], none), s)
  | .renew n => do let s ← streams.Streams.renew c o s n; .ok (([], none), s)
  | .close => do let s ← streams.Streams.close c o s; .ok (([], none), s)
def calls (s : streams.Streams P) : List (Code P) → Result (List (Gives P) × streams.Streams P)
  | [] => .ok ([], s)
  | x :: xs => do let (y, s) ← call c o s x; let (ys, s) ← calls s xs; .ok (y :: ys, s)
end

/-! ## The refinement -/
/-- Each call returns from each good state, gives the value of the specification, and leaves a good state. -/
def Steps : Prop := ∀ (P : Type) [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P), Lawful c o →
  streams.Streams.new c o ⦃ s => toStreams s = {} ∧ ∀ B, (toStreams s).Good B ⦄ ∧
  ∀ B s, (toStreams s).Good B → (toStreams s).Room B →
    (∀ x, (toCall x).Fits B → call c o s x ⦃ r => toStreams r.2 = (step (toStreams s) (toCall x)).1 ∧
      r.1 = (step (toStreams s) (toCall x)).2.gives ∧ (toStreams r.2).Good B ⦄) ∧
    (∀ p n waiting new, streams.Streams.due c o s p n waiting new ⦃ r =>
      toAsked r = (toStreams s).due p (toName n) (waiting.map toAsked) (toAsked new) ⦄) ∧
    ∀ (F : Type) (inst : core.ops.function.Fn F RName Bool) (f : F) (held : Name → Bool),
      (∀ n, inst.call f n = .ok (held (toName n))) →
      streams.Streams.forget c o inst s f ⦃ r => toStreams r = (toStreams s).forget held ⦄

def Rules : Prop :=
  (∀ n, streams.lane n ⦃ k => k.val = (toName n).lane ⦄) ∧
  ∀ waiting new drew, streams.waits waiting new drew ⦃ r => r.map toAsked = waits (waiting.map toAsked) (toAsked new) drew ⦄

def toShards {S : Type} (m : BTreeMap U16 S Global) : List (ℕ × S) := read (·.val) id m
def toGathered {S : Type} (g : streams.Gathered S) : List (Bytes × List (ℕ × S)) := read (Rust.bytes ·.val) toShards g
/-- Shards go to decoding only as f + 1 shards of distinct parties that were given under one top. -/
def Gathers : Prop := ∀ S : Type,
  streams.Gathered.Insts.CoreDefaultDefault.default S ⦃ g => toGathered g = [] ⦄ ∧
  ∀ (g : streams.Gathered S) (f : Usize) (k : U16) top shard given, f.val < 2 ^ 32 → Filed f.val given (toGathered g) →
    given (Rust.bytes top.val) (k.val, shard) → streams.Gathered.gather g f k top shard ⦃ r =>
      (toGathered r.2, r.1.map toShards) = gather (toGathered g) f.val k.val (Rust.bytes top.val) shard ∧
      Filed f.val given (toGathered r.2) ∧ ∀ m ∈ r.1, Rises (toShards m) ∧ (toShards m).length = f.val + 1 ∧
        ∀ y ∈ toShards m, given (Rust.bytes top.val) y ⦄

def Refines : Prop := Words64 → Steps ∧ Rules ∧ Gathers

/-! ## Runs of the code -/
/-- Each run of the translated calls from Streams::new returns, and Φ holds of it wherever it is cut in two. -/
def OfCode (Φ : Property) : Prop := Words64 →
  ∀ (P : Type) [LinearOrder P] (c : core.clone.Clone P) (o : core.cmp.Ord P), Lawful c o →
  ∀ B (first later : List (Code P)), Fit B ((first ++ later).map toCall) →
    (do let s ← streams.Streams.new c o
        let (_, s) ← calls c o s first
        let (ys, t) ← calls c o s later
        .ok (s, ys, t)) ⦃ r => ∃ outs : List (Out P), r.2.1 = outs.map (·.gives) ∧ outs.length = later.length ∧
      Φ P B (toStreams r.1) ((later.map toCall).zip outs) (toStreams r.2.2) ⦄

def Claim : Prop := Refines ∧ OfCode Agrees ∧ OfCode Bounded ∧ OfCode Marked ∧ OfCode Windowed ∧ OfCode Exact ∧ OfCode Awake ∧ OfCode Told ∧ OfCode Spared ∧ OfCode Apart ∧
  OfCode Faithful ∧ OfCode Once ∧ OfCode Serves ∧ OfCode Fresh ∧ OfCode Allowance

end Refine.ChainStreams
