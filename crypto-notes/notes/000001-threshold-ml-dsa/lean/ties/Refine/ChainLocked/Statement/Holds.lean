import Refine.ChainLocked.Spec.Held
import Refine.ChainLocked.Spec.Rules
import Refine.Freshet.Statement.Prepare.Claims
import Refine.Maps.Set
import Rust.ChainLocked.Funs
/-! # Rust values of chain-locked as values of the specification, and the laws of the calls that leave

Each Rust state is read by a function and keeps an invariant. The keys of maps and sets are u64, usize and arrays of 48 bytes, in
the order of numbers and of a dictionary. The laws name the Rust functions against which they were read. -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii quorum)
open Refine.Chain (dig toCommittee Formed Agrees SignedBy chunk)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting digest)
open Refine.RangeKeys (Wide)
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)

/-- A string has under 2^60 bytes, and a time lies under 2^90 nanoseconds. -/
def Small (l : List U8) : Prop := l.length < 2 ^ 60
def Soon (t : core.time.Duration) : Prop := t.nanos < 2 ^ 90
/-- A map with numbers as keys, as a list and as a function. -/
def listOf {ty V W} (f : V → W) (m : BTreeMap (UScalar ty) V Global) : List (ℕ × W) := m.items.map fun x => (x.1.val, f x.2)
def funOf {ty V W} (f : V → W) (m : BTreeMap (UScalar ty) V Global) (k : ℕ) : Option W := (look m.items k).map f
abbrev bytesOf (x : Slice U8) : Bytes := bytes x.val
abbrev ownedOf (x : alloc.vec.Vec U8) : Bytes := bytes x.val
def sigs (l : List (Option chain_scheme.keys.Signature)) : List (Option Bytes) := l.map (·.map bytesOf)
/-- One place for each of n members, with signatures of 3,309 bytes. -/
def Places (n : ℕ) (l : List (Option chain_scheme.keys.Signature)) : Prop := l.length = n ∧ ∀ σ, some σ ∈ l → σ.val.length = 3309

/-! ## The calls that leave -/

def cutOf (x : chain_relay.layout.Shape) : Spec.Shape := ⟨nats x.signers.val, x.part.val, x.head.val, x.tail.val⟩
/-- Words have 64 bits. The calls below chain-core answer as S, those below freshet as O, the relay's Lists::frame and
Lists::shape (relay/src/layout.rs) as R, and wire::digest is the hash of S under its label. All of them return. -/
structure Runs (X : Ext) (S : Suite) (O : Oracles) (R : Relay) : Prop where
  wide : Wide
  chain : @Agrees S X.toChain
  locks : Refine.Freshet.Runs X.toFreshet O
  frame : ∀ (n : Usize) (x : Slice U8), 1 ≤ n.val → n.val < 2 ^ 32 → X.ext_frame n x ⦃ r => r.map ownedOf = R.frame n.val (bytesOf x) ⦄
  shape : ∀ (n : Usize) (x : Slice U8), 1 ≤ n.val → n.val < 2 ^ 32 → X.ext_shape n x ⦃ r =>
    r.map cutOf = R.shape n.val (bytesOf x) ∧ ∀ y ∈ r, y.signers.val.length ≤ n.val ⦄
  digest : ∀ l x : Slice U8, l.val ≠ [] → l.val.length ≤ 32 → X.prepare_wire_digest l x ⦃ r => dig r = S.hash (bytesOf l) (bytesOf x) ⦄
/-- The vote keys of the term with committee K and domain d: Party::verify, Party::sign and Party::certificate in
scheme/src/voters.rs. What the node signs at this call is sign. The clauses verify and list are tested for the backend Plain (locked/tests/laws), and other backends must give
the same verdicts (FIPS 204's, after the test on listed keys). It leaves out that a failed signature marks a fault.
The caller gives keys and session one domain. -/
structure KeysAre {κ} (i : ext.Keys κ) (k : κ) (S : Suite) (K : Committee) (d : Digest) (sign : Bytes → Option Bytes) : Prop where
  verify : ∀ (m : Usize) (body σ : Slice U8), m.val < 2 ^ 32 → Short body.val →
    i.verify k m body σ ⦃ b => b = true ↔ SignedBy S K d (bytesOf body) m.val (bytesOf σ) ⦄
  sign : ∀ body : Slice U8, Short body.val →
    i.sign k body ⦃ r => r.map bytesOf = sign (bytesOf body) ∧ ∀ σ ∈ r, σ.val.length = 3309 ⦄
  list : ∀ l : Slice _, Places K.length l.val → i.list k l ⦃ r => r.map bytesOf = quorumList (sigs l.val) ⦄
/-- The checks of many signatures: Party::check_certificate, Party::check, and Party::verify on each place of a list. -/
structure ChecksAre {κ} (i : ext.Checks κ) (k : κ) (S : Suite) (K : Committee) (d : Digest) : Prop where
  quorum : ∀ body l : Slice U8, Short body.val →
    i.quorum k body l ⦃ b => b = true ↔ Signs S K d (bytesOf body) (quorum K.length) (bytesOf l) ⦄
  count : ∀ (body : Slice U8) (c : Usize) (l : Slice U8), Short body.val →
    i.count k body c l ⦃ b => b = true ↔ Signs S K d (bytesOf body) c.val (bytesOf l) ⦄
  each : ∀ (who : Slice Usize) (bodies : Slice (alloc.vec.Vec U8)) (l : Slice U8), bodies.val.length = who.val.length →
    (∀ i ∈ who.val, i.val < 2 ^ 32) → (∀ b ∈ bodies.val, Short b.val) → Setting.listLen ⟨K.length⟩ who.val.length ≤ l.val.length →
    i.each k who bodies l ⦃ b => b = true ↔ ∀ j < who.val.length,
      SignedBy S K d (owned bodies.val)[j]! (nats who.val)[j]! (chunk K.length j (bytesOf l)) ⦄
/-- The rest of the node, as the holder of votes meets it when no other task acts during its call. -/
structure Node where (notes : notes.Notes) (out : List Bytes) (fault : Bool) (now : core.time.Duration)
/-- The implementation of Host for Live in locks.rs, line by line, on the translated calls of Notes. The outbox puts the epoch
before each message if a multiplexer stands above the channel, and a node with no outbox forms nothing. -/
def host [Ext] : ext.Host Node where
  put e m := ok { e with out := e.out ++ [bytesOf m] }
  fault e := ok { e with fault := true }
  opened e v := do let k ← notes.Notes.impl.opened e.notes v; ok (k, e)
  «open» e v k := do let x ← notes.Notes.open e.notes v k; ok { e with notes := x }
  settle e v := do let x ← notes.Notes.settle e.notes v e.now; ok { e with notes := x }

/-! ## Forms and records -/

def certOf : forms.Certificate → Cert
  | .List l => .list (bytesOf l)
  | .Salted l p => .salted (bytesOf l) (bytesOf p)
  | .Signed x => .signed (bytesOf x)
/-- As the reader of certificates ensures: the polynomial fits its part. -/
def CertGood : forms.Certificate → Prop
  | .List l | .Signed l => Small l.val
  | .Salted l p => Small l.val ∧ p.val.length ≤ 3309
def boardOf (b : record.Board) : Board := ⟨bytesOf b.running, b.retired, bytesOf b.next⟩
def storedOf (x : U64 × record.Board × record.Board) : ℕ × Board × Board := (x.1.val, boardOf x.2.1, boardOf x.2.2)
def afterOf (a : record.After) : After := ⟨a.height.val, boardOf a.board, a.locked⟩
def recordsOf (r : record.Records) : Records :=
  ⟨fun x => (look r.blocks.items (numbersOf x)).map afterOf, r.committee.map toCommittee, funOf bytesOf r.cards,
    (r.stored.1.val, boardOf r.stored.2), r.asked.map (·.val)⟩
where numbersOf (x : Bytes) : List ℕ := x.map (·.val)
def RecordsGood (r : record.Records) : Prop :=
  Rises r.blocks.items ∧ Rises r.cards.items ∧ ∀ K ∈ r.committee, Formed K.members.val
def settledOf (x : record.Settled) : Spec.Settled :=
  ⟨x.recorded.map (bytes ·.val), x.retired, x.turn, x.write.map fun w => (boardOf w.1, boardOf w.2)⟩

/-! ## The session and the held votes -/

def sessionOf (x : session.Session) : Session :=
  ⟨⟨x.setting.n.val⟩, cardedOf x.carded, x.table.map (tableOf ·.val), x.holding.map (holdingOf ·.val)⟩
/-- The setting serves the card and the table, the table is that of the card, and the holding is that of the table. -/
structure SessionGood (x : session.Session) : Prop where
  (setting : SettingIs x.setting (sessionOf x).s) (card : CardedGood (sessionOf x).s x.carded)
  (table : ∀ T ∈ x.table, TableGood T.val ∧ (tableOf T.val).s = (sessionOf x).s ∧ T.val.tab = x.carded.tab)
  (holding : ∀ h ∈ x.holding, ∃ T ∈ x.table, h.val.tab = T.val.tab ∧ HoldingGood (tableOf T.val) h.val)
def scopeOf (K : Committee) (x : held.Scope) : Scope :=
  ⟨K, dig x.domain, x.epoch.val, sessionOf x.session.val, bytes x.coins.val.val, x.forms⟩
/-- The session is good and is for a committee of this size, as Scheme::new asserts. -/
def ScopeGood (K : Committee) (x : held.Scope) : Prop := SessionGood x.session.val ∧ K.length = x.session.val.setting.n.val
def pairOf (x : alloc.vec.Vec U8 × freshet.notarization.Opened) : Bytes × Refine.Freshet.Spec.Opened := (ownedOf x.1, openedOf x.2)
/-- What a head opens was read among n parties, on a short message. -/
def OpenedGood (n : ℕ) (o : freshet.notarization.Opened) : Prop := o.n.val = n ∧ Short o.message.val
def knownOf (k : notes.Known) : Known := ⟨ownedOf k.message, ownedOf k.head, openedOf k.opened⟩
def endedOf (x : notes.Ended) : Ended := ⟨x.at.nanos, x.skipped, x.done⟩
def notesOf (x : notes.Notes) : Notes := ⟨funOf knownOf x.opened, listOf endedOf x.ended⟩
/-- Views lie below 2^61. -/
structure NotesGood (n : ℕ) (x : notes.Notes) : Prop where
  (opened : Rises x.opened.items) (known : ∀ y ∈ x.opened.items, y.1.val < 2 ^ 61 ∧ OpenedGood n y.2.opened)
  (ended : Rises x.ended.items) (times : ∀ y ∈ x.ended.items, y.1.val < 2 ^ 61 ∧ Soon y.2.at)
def madeOf (r : core.result.Result (Option (alloc.vec.Vec U8)) Unit) (h : freshet.holding.Holding) : Option (Option Bytes) × Refine.Freshet.Spec.Holding :=
  (match r with | .Ok v => some (v.map ownedOf) | .Err _ => none, holdingOf h)
def heldOf : held.Held → Held
  | .Plain σ => .plain (bytesOf σ)
  | .Row σ x => .row (bytesOf σ) (ownedOf x)
  | .Share x => .share (ownedOf x)
def HeldGood : held.Held → Prop
  | .Plain σ | .Row σ _ => σ.val.length = 3309
  | .Share _ => True
def kindOf (k : held.Kind) : Kind := ⟨sigs k.plain.val, k.done.map certOf, k.unseen.map ownedOf⟩
def envOf (e : Node) : Env := ⟨notesOf e.notes, e.out, e.fault, e.now.nanos⟩
def NodeGood (n : ℕ) (e : Node) : Prop := NotesGood n e.notes ∧ Soon e.now
section
variable [Lock] (O : Oracles) (s : Setting)
def gatherOf (g : held.Gather) : Gather :=
  ⟨ownedOf g.message, votesOf g.rows, sigs g.signed.val, sharesOf g.shares,
    fun k => (g.kinds.val[k.toNat]?.map kindOf).getD ⟨[], none, none⟩⟩
structure GatherGood (g : held.Gather) : Prop where
  (message : g.message.val.length < 2 ^ 60 + 73) (rows : RowsGood O s g.rows) (signed : Places s.n g.signed.val) (shares : SharesGood O s g.shares)
  (two : g.kinds.val.length = 2) (kinds : ∀ k ∈ g.kinds.val, Places s.n k.plain.val ∧ ∀ c ∈ k.done, CertGood c)
def stateOf (x : held.State) : State := ⟨listOf (·.val.map gatherOf) x.gathers, nats x.strikes.val⟩
/-- **The room for votes.** At most 32 views are held, each with one to three gathers on different messages. -/
structure StateGood (x : held.State) : Prop where
  (rises : Rises x.gathers.items) (views : x.gathers.items.length ≤ 32) (strikes : x.strikes.val.length = s.n)
  (held : ∀ y ∈ x.gathers.items, y.2.val ≠ [] ∧ y.2.val.length ≤ 3 ∧ (y.2.val.map (·.message)).Nodup ∧ ∀ g ∈ y.2.val, GatherGood O s g)
end
/-- The counts of tests, meetings and decodings lie below 2^61. The claim Counts bounds their growth. -/
def Calm (x : held.State) : Prop := ∀ y ∈ x.gathers.items, ∀ g ∈ y.2.val,
  g.rows.tally.tests.val < 2 ^ 61 ∧ g.shares.tally.tests.val < 2 ^ 61 ∧ g.shares.met.val < 2 ^ 61 ∧ g.shares.decodings.val < 2 ^ 61

/-! ## The preparation -/
open prepare

def headOf (h : wire.Head) : Head := ⟨bytes h.term.val, h.epoch.val, h.attempt.val, h.kind.val, h.about.val⟩
def pieceOf (x : wire.Head × Usize × Usize × Slice U8) : Piece := ⟨headOf x.1, x.2.1.val, x.2.2.1.val, bytesOf x.2.2.2⟩
def partialOf (p : wire.Partial) : Partial := ⟨headOf p.head, p.total.val, listOf ownedOf p.pieces⟩
def arrivalsOf (a : wire.Arrivals) : Arrivals := fun k => if k.2 < 256 then funOf partialOf a (256 * k.1 + k.2) else none
/-- Each held piece is whole for its message, whose length lies under 2^32. -/
def ArrivalsGood (a : wire.Arrivals) : Prop := Rises a.items ∧ ∀ y ∈ a.items, Rises y.2.pieces.items ∧ y.2.total.val < 2 ^ 32 ∧
  ∀ z ∈ (partialOf y.2).pieces, Piece.Whole ⟨headOf y.2.head, y.2.total.val, z.1, z.2⟩
def waitingOf (w : wire.Head × bytes.bytes.Bytes × Usize) : Waiting := ⟨headOf w.1, bytesOf w.2.1, w.2.2.val⟩
def pipeOf (p : wire.Pipe) : Pipe :=
  ⟨(p.out.val.zip p.refused.val).map fun l => ⟨l.1.items.map waitingOf, l.2.map (·.val)⟩, p.credit.val, p.pumped.val, p.next.val⟩
/-- Each member has a queue and a time. The next piece of a message lies inside it, and times lie below 2^63. -/
structure PipeGood (p : wire.Pipe) : Prop where
  (lanes : p.refused.val.length = p.out.val.length) (times : ∀ t, some t ∈ p.refused.val → t.val < 2 ^ 63)
  (places : ∀ q ∈ p.out.val, ∀ w ∈ q.items, Small w.2.1.val ∧ (w.2.2.val < w.2.1.val.length ∨ w.2.2.val = 0))
def planOf (g : Prepare.Group) (x : rules.Plan) : Plan :=
  ⟨x.me.val, bytes x.term.val, x.epoch.val, g, Prepare.shapeOf x.shape.val, x.began.val, x.tried.val,
    {i | i ∈ nats x.carded.items}, x.recorded.map (bytes ·.val)⟩
/-- The plan is on the group g, with a shape that fits it, as the actor tests before it makes a plan. -/
def PlanGood (g : Prepare.Group) (x : rules.Plan) : Prop :=
  Prepare.GroupIs x.group.val g ∧ (Prepare.shapeOf x.shape.val).Fits g ∧ Ascends x.carded.items
def triples (l : List U64) : Set (ℕ × ℕ × ℕ) := {y | y.2.1 < 256 ∧ y.2.2 < 256 ∧ 65536 * y.1 + 256 * y.2.1 + y.2.2 ∈ nats l}
def gateOf (x : rules.Gate) : Gate := ⟨headOf x.head, x.coordinator.val, triples x.seen.items, triples x.asked.items⟩
def GateGood (x : rules.Gate) : Prop := Ascends x.seen.items ∧ Ascends x.asked.items
def routeOf : rules.Route → Route
  | .Drop => .drop | .Early => .early | .Call => .call | .Begin => .begin | .Take => .take

end Refine.ChainLocked
