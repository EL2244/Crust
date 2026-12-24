import Refine.ChainFields.Spec
import Refine.Seed.Statement.Bridge
import Rust.ChainFields.Funs
/-! # The modules votes and parts of chain-prepared compute the fields, certificates and leaders of specs/simplex-prepared.md

Sides, Starts, Forms, Records and Parts say that each call returns under the premises below, on any bytes from peers, and
gives the whole value of Spec. Tables says that a table of Varve's session answers by the functions shows and openedBy of
Refine.Seed.Bridge. Reaches says that a seed which is opened comes from a call of Row::open_seed, and Genuine that on a
final table of the session's game it is the game's seed outside the event OtherOpening, which Bridge.Bounds bounds. The
other claims are properties of Spec. No game is played here with these calls. No claim says that a table which the code
certifies is final, or that an honest member's field passes. Statement/OneSeed.lean has one seed and one leader for a view.

*Premises.* Words have 64 bits. A committee has 1 to 1,024 members, and with a table as many as the table, which
Fields::new tests by the call serves. Table and setup come from Setup::new and from a session or Table::from_bytes,
and the table is held with the digest of its head, as Reads::table gives it.
Varve's hashes, ML-KEM and ML-DSA return as pure functions (CallsAre). For the hashes that draw values, H(pad; ·) on a
peer's key among them, this rests on Streams of Refine.Seed.Witness, which is not proved. A field has eight bytes or more, as its codec ensures. A part has room for a
signature and fewer than 2^32 bytes. Parts asks nothing of the size of the committee or the length of a body. The codec of side certificates (src/codec.rs, the traits in fields.rs
and Commonware's codec) writes the bytes of Spec and reads just these (Codec, read in commonware-codec 2026.10.0,
types/bytes.rs, types/primitives.rs and varint.rs, and tested in tests/twin/votes.rs).
*Outside.* The traits of Commonware that hand over rounds, votes and members. The callers that put values into the record,
read it and set its floor and parents, so no claim says that a held seed was opened. The choice of Reads in service.rs,
the call of Reads::table in Fields::new, the derived Clone of Reads,
and the tests of membership in fields.rs that keep a stored half or an unfit voter from signing. That Assemble follows
VerifyVote, since it tests no epoch and reads the view from the lowest field alone. That the list takes the T lowest
signers too (chain-scheme), and that a body holds the side certificate before the list (chain-seeded). The relay's Lists
and its test that restore undoes arrange. The views and seeds that blocks show, the compiler, the translators, the
success of allocation, wiping, and the models of Rust's library and of Bytes. -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP chain_fields Spec Classical
open Common (Bytes)

def Words64 : Prop := Usize.max = 2 ^ 64 - 1

/-! ## Rust values as values of the specification -/
abbrev RValue := Array U8 32#usize × bytes.bytes.Bytes
def toValue (v : RValue) : Bytes × Bytes := (Rust.bytes v.1.val, Rust.bytes v.2.val)
def toCert (c : votes.Certificate) : Cert :=
  ⟨c.seed.map (Rust.bytes ·.val), Rust.bytes c.tail.val, Rust.bytes c.voters.val, Rust.bytes c.fields.val⟩
def toRefusal : votes.Refusal → Refusal
  | .Malformed i => .malformed i.val | .Unknown i => .unknown i.val | .Twice i => .twice i.val
  | .Few q k => .few q.val k.val | .Failed => .failed
def toAt (a : U64 × U64) : At := toLex (a.1.val, a.2.val)
def toRecord (r : votes.Record) : Record RValue :=
  ⟨r.held.items.map fun x => (toAt x.1, x.2), toAt r.floor, toAt r.tested, toAt r.built⟩
def octets (o : Option (alloc.vec.Vec U8)) : Option Bytes := o.map (Rust.bytes ·.val)

section
variable [Ext]
/-- The calls on the table of p return the answers of A. -/
def Answers (p : votes.Prepared) (A : Table) : Prop :=
  A.n = p.setup.val.n.val ∧ A.n ≤ 128 ∧ A.f = p.setup.val.f.val ∧ A.f ≤ 128 ∧ A.dealers = Rust.nats p.table.head.dealers.val ∧
  ∀ view, votes.Prepared.row p view ⦃ o => o.isSome = A.seeded view.val ∧ ∀ row ∈ o,
    (∀ j keys, votes.Prepared.check p row view j keys ⦃ b => b = A.check view.val j.val (Rust.bytes keys.val) ⦄) ∧
    ∀ voters fields, votes.Prepared.open p row view voters fields ⦃ r =>
      r.map toValue = A.opens view.val (Rust.nats voters.val) (Rust.owned fields.val) ⦄ ⦄
/-- h holds the head of the table of p with its digest. -/
def Hashes (p : votes.Prepared) (h : varve.table.HashedHead) : Prop :=
  h.head = p.table.head ∧ varve.table.head_id h.head = .ok h.id
/-- The half s is S. -/
def Is (s : votes.Side) (S : Side) : Prop :=
  S.epoch = s.epoch.val ∧ S.members = s.members.val ∧ 1 ≤ S.members ∧ S.members ≤ 1024 ∧
    match s.reads with
    | .Nothing => S.reads = .nothing
    | .Unchecked => S.reads = .unchecked
    | .Table p h => ∃ A, S.reads = .table A ∧ Answers p.val A ∧ A.n = S.members ∧ Hashes p.val h.val
/-- The voter's keys on each row of the table are own. With no voter there are none. -/
def Owns (s : votes.Side) (voter : Option (alloc.sync.Arc varve.table.Voter)) (own : ℕ → Option Bytes) : Prop :=
  match voter with
  | none => own = fun _ => none
  | some vt => ∀ p h, s.reads = .Table p h → ∀ view row, votes.Prepared.row p.val view = .ok (some row) →
    votes.Prepared.field p.val row view vt.val ⦃ r => octets r = own view.val ∧ ∀ k ∈ r, k.length < 2 ^ 32 ⦄

/-- The four calls of the side half. -/
def Sides : Prop := ∀ s S, Is s S →
  (∀ size voter own epoch view, Owns s voter own →
    votes.Side.sign s size voter epoch view ⦃ r => octets r = S.sign size.val own epoch.val view.val ⦄) ∧
  (∀ epoch view signer (b : Slice U8), 8 ≤ b.length → votes.Side.passes s epoch view signer b ⦃ r =>
    r = true ↔ S.Passes epoch.val view.val signer.val (Rust.bytes b.val) ⦄) ∧
  (∀ epoch view c, votes.Side.verify s epoch view c ⦃ r =>
    r.map (·.map toValue) = S.verify epoch.val view.val (toCert c) ⦄) ∧
  ∀ l : Slice (U32 × Option bytes.bytes.Bytes), (∀ x ∈ l.val, ∀ b ∈ x.2, 8 ≤ b.length) → votes.Side.assemble s l ⦃ r =>
    (match r with | .Ok x => .ok (toCert x.1, x.2.val) | .Err e => .error (toRefusal e)) =
      S.assemble (l.val.map fun x => (x.1.val, x.2.map (Rust.bytes ·.val))) ⦄

/-- With no premise: a certificate that passes with a seed bears the seed and the packed tail that Row::open_seed gave on a
row of the table, for the voters and the keys of this certificate. -/
def Reaches : Prop := ∀ s epoch view c v, votes.Side.verify s epoch view c = .ok (some (some v)) →
  ∃ p h, s.reads = .Table p h ∧ ∃ rw ∈ p.val.table.rows.val, ∃ voters fields o,
    varve.setup.set_of c.voters.to_slice 0#usize p.val.setup.val.n = .ok (some voters) ∧
    votes.Prepared.cut p.val voters.deref c.fields = .ok (some fields) ∧
    varve.table.Row.open_seed rw p.val.setup.val p.val.table.head view voters.deref fields.deref = .ok (some o) ∧
    v.1 = o.1 ∧ c.seed = some o.1 ∧ ∃ (rest : Slice U16) (tail : alloc.vec.Vec U8), rest.val = o.2.val.drop 21 ∧
      varve.open.packed rest = .ok tail ∧ v.2.val = tail.val ∧ c.tail.val = tail.val

/-- The tests of Fields::new: the table serves the committee, and the voter's keys pass on view 1. -/
def Starts : Prop := ∀ p : votes.Prepared,
  (∀ members helpers, votes.Prepared.serves p members helpers ⦃ b =>
    b = true ↔ p.setup.val.n = members ∧ p.setup.val.f.val < helpers.val ∧ p.table.rows.val ≠ [] ⦄) ∧
  ∀ A j vt own, Answers p A → votes.Prepared.row p 1#u64 = .ok (some 0#usize) →
    votes.Prepared.field p 0#usize 1#u64 vt ⦃ r => octets r = own ⦄ →
    votes.Prepared.fits p j vt ⦃ b => b = true ↔ ∃ keys ∈ own, A.check 1 j.val keys ⦄

/-- The codec writes the bytes of a certificate, and reads just the bytes of certificates within its bounds. -/
def Codec : Prop :=
  (∀ c : votes.Certificate, c.tail.length < 2 ^ 32 → c.fields.length < 2 ^ 32 →
    codec.encoded c ⦃ r => Rust.bytes r.val = (toCert c).bytes ⦄) ∧
  ∀ n b, n.val ≤ 1024 → codec.first n b ⦃ r =>
    r.map (fun x => (toCert x.1, x.2.val)) = (first n.val (Rust.bytes b.val)).map fun c => (c, c.bytes.length) ⦄

/-- The value x for a committee of 1 to 1,024 members, and a refusal for each other n. -/
def sized {α : Type} (n : ℕ) (x : Option α) : Option α := if 1 ≤ n ∧ n ≤ 1024 then x else none
/-- The calls on frames and parts, for each n and on bytes of any length. -/
def Parts : Prop := Codec → ∀ (part n : Usize) (b : Slice U8), 3309 ≤ part.val → part.val < 2 ^ 32 →
  parts.arrange part n b ⦃ r => octets r = sized n.val (arrange part.val n.val (Rust.bytes b.val)) ⦄ ∧
  parts.restore part n b ⦃ r => octets r = sized n.val (restore part.val n.val (Rust.bytes b.val)) ⦄ ∧
  parts.before n b ⦃ r => r.map (·.val) = sized n.val (before n.val (Rust.bytes b.val)) ⦄
end

/-- Fields, the bound on keys and leaders. -/
def Forms : Prop :=
  (∀ size view (keys : Slice U8), keys.length < 2 ^ 32 →
    votes.field size view keys ⦃ r => octets r = field size.val view.val (Rust.bytes keys.val) ⦄) ∧
  (∀ b : Slice U8, 8 ≤ b.length → votes.view_of b ⦃ r => r.val = viewOf (Rust.bytes b.val) ⦄ ∧
    ∀ len, votes.ends_at b len ⦃ r => r = (keysOf (Rust.bytes b.val) len.val).isSome ⦄) ∧
  (∀ n : Usize, n.val ≤ 1024 → votes.max_fields n ⦃ r => r.val = maxFields n.val ⦄) ∧
  ∀ epoch view seed (n : U32), 1 ≤ n.val →
    votes.elect epoch view seed n ⦃ r => r.val = leader epoch.val view.val (seed.map (Rust.bytes ·.val)) n.val ∧ r.val < n.val ⦄ ∧
    ∀ s, votes.drawn s n ⦃ r => r.val = leader 0 0 (some (Rust.bytes s.val)) n.val ⦄

/-- The rounds rise, and at most 65,536 are held. -/
def Spec.Record.Good {V : Type} (r : Record V) : Prop := r.held.Pairwise (·.1 < ·.1) ∧ r.held.length ≤ 65536
def Records : Prop :=
  votes.Record.Insts.CoreDefaultDefault.default ⦃ r => toRecord r = ⟨[], toLex (0, 0), toLex (0, 0), toLex (0, 0)⟩ ⦄ ∧
  ∀ r a v, (toRecord r).Good → votes.Record.put r a v ⦃ r' => toRecord r' = (toRecord r).put (toAt a) v ⦄

def Refines : Prop := Words64 → (∀ _ : Ext, Sides ∧ Starts ∧ Parts) ∧ Forms ∧ Records

/-! ## The table of a session -/
section
open Refine.Seed Refine.Seed.Bridge
def u16 (j : ℕ) : U16 := ⟨BitVec.ofNat 16 j⟩
def vecOf (b : Bytes) : alloc.vec.Vec U8 :=
  if h : b.length ≤ Usize.max then .from (Rust.unbytes b) (by simpa using h) else .new U8
/-- The answers of the machine's table t under the head hd. A view reads its row, a field passes if it shows a point, and
T rising voters whose fields pass open the seed H(seed; ·) and the packed tail of the value. -/
def answers {st : varve.setup.Setup} (O : Calls) (t : Made st) (hd : varve.table.Head) : Table :=
  let row (view : ℕ) : Session.Rows st := .ofNat _ ((rowOfView st.plan view).getD 1 - 1)
  { n := st.n.val, f := st.f.val, dealers := Rust.nats hd.dealers.val
    seeded view := (rowOfView st.plan view).isSome
    check view j keys := (Session.shows O.H nobody t hd (row view) (u16 j) (Rust.unbytes keys)).isSome
    opens view voters fields := (openedBy O t hd (row view) (voters.map u16) (fields.map vecOf)).map fun y =>
      (List.ofFn (O.seed t.run.1 view (Session.packF (List.ofFn (n := 21) y.1))),
        (Session.packF ((padList y).drop 21)).map (.ofNat 256)) }

/-- A voter's keys: one short key, or long keys that begin with a set of f + 1 members. -/
def Shaped (n : ℕ) (k : Bytes) : Prop := k.length = 32 ∨ (k.length = long (faults n) ∧ Helped n k)
/-- What the properties below take from a table. Keys that pass have the form that Undone asks. -/
structure Spec.Table.Sound (A : Table) : Prop where
  size : A.n ≤ 128 ∧ A.f = faults A.n
  late : ((List.range' 1 A.n).filter (· ∉ A.dealers)).length ≤ A.f
  opens : ∀ view voters fields, (∀ j ∈ voters, 1 ≤ j ∧ j ≤ A.n) → (∀ b ∈ fields, b.length < 2 ^ 32) →
    ((A.opens view voters fields).isSome ↔ voters.length = quorum A.n ∧ fields.length = quorum A.n ∧
      voters.Pairwise (· < ·) ∧ ∀ x ∈ voters.zip fields, A.check view x.1 x.2) ∧
    ∀ v ∈ A.opens view voters fields, v.1.length = 32 ∧ v.2.length ≤ 308
  shape : ∀ view j keys, A.check view j keys → Shaped A.n keys

/-- A table that holds a well-formed table of the session's machine, as each table does that a member ends with or that
Table::from_bytes gives, answers as that table, view 1 reads its first row, Reads::table hashes its head, and a voter made on it owns the keys that its
party derives. Voter::on gives this voter if the head bears the setup's name, the setup lists both keys of the party at j
and the joins name the run (Refine.Seed.Session.Names). -/
def Tables : Prop := Words64 → ∀ (_ : Ext) (O : Calls) (p : votes.Prepared) (t : Made p.setup.val),
  CallsAre O → SetupOk p.setup.val → Formed t → Session.TableIs O.H t p.table → Accepted p.setup.val p.table →
  Answers p (answers O t p.table.head) ∧ (answers O t p.table.head).Sound ∧
  votes.Prepared.row p 1#u64 = .ok (some 0#usize) ∧
  votes.Reads.table ⟨p⟩ ⦃ r => ∃ h, r = .Table ⟨p⟩ h ∧ Hashes p h.val ⦄ ∧
  ∀ id (j : U16) (c : Slice U8) epoch members h, j.val ≤ 128 → c.val = p.table.capsules.val →
    varve.table.Voter.new id j p.table.head c ⦃ r => ∃ vt ∈ r, Owns ⟨epoch, members, .Table ⟨p⟩ h⟩ (some ⟨vt⟩) fun view =>
      let v : Session.Rows p.setup.val := .ofNat _ ((rowOfView p.setup.val.plan view).getD 1 - 1)
      (fieldOf O t v (pt j) (keyOf O id t v (pt j))).map (·.map (.ofNat 256)) ⦄

open _root_.Seed.Session _root_.Seed.Session.Real in
/-- Take a state of the session's game, outside calls whose H(key; ·), H(pad; ·) and H(seed; ·) answer as its draw, a table
of the code that holds one of its final tables, and a certificate that passes with a seed, on whose keys H(pad; ·) was
asked, as a verifier's call asks it. Outside the event OtherOpening the seed is the game's seed of the view for a run
with this table's digest, and the tail packs the tail of the true value, up to residues modulo 3329. -/
def Genuine : Prop := ∀ (X : Ext) (p : votes.Prepared) (Pr G Col : Type) [Fintype Pr] A k
  (w : Frame (Session.model p.setup.val) Pr A Key G Col k) ct (z : Draws w Dig Key) (σ : State w Dig) O t epoch members
  h e view c v, Final O ct z σ X.toVarveKeys.toExt t p.table → ¬OtherOpening ct z σ →
  votes.Side.verify ⟨epoch, members, .Table ⟨p⟩ h⟩ e view c = .ok (some (some v)) →
  let row := (Session.model p.setup.val).row (v64 view.val)
  (∀ (voters : alloc.vec.Vec U16) (fields : alloc.vec.Vec (alloc.vec.Vec U8)),
    varve.setup.set_of c.voters.to_slice 0#usize p.setup.val.n = .ok (some voters) →
    votes.Prepared.cut p voters.deref c.fields = .ok (some fields) → ∀ i < voters.length,
    ∀ J ∈ decodeField p.setup.val p.table.head voters.val[i]! fields.val[i]!.val, ∀ h ∈ J.1,
      (t.run, row, pt voters.val[i]!, h, J.2 h) ∈ σ.asked) →
  ∃ r D, Of z σ r D t ∧ key v.1 = z.seed (z.hash (.run r)) (v64 view.val) (value σ r D row 0).1 ∧
    ∃ (rest : Slice U16) (tail : alloc.vec.Vec U8), fvs rest.val = (padList (value σ r D row 0)).drop 21 ∧
      varve.open.packed rest = .ok tail ∧ v.2.val = tail.val
end

/-! ## What the specification gives -/
/-- A field shows its view and its keys, so it passes just if keys of the party's length do. Bytes that show keys are the
field of these keys. Fields of 24 + 32h bytes have room for long keys if f < h. -/
def Signed : Prop :=
  (∀ size view keys b, view < 2 ^ 64 → field size view keys = some b →
    b.length = size ∧ viewOf b = view ∧ keysOf b keys.length = some keys ∧
    ∀ (S : Side) A i, S.table view = some A → i < S.members → keys.length = A.len (i + 1) →
      (S.Passes S.epoch view i b ↔ A.check view (i + 1) keys)) ∧
  (∀ b len keys, keysOf b len = some keys → field b.length (viewOf b) keys = some b) ∧
  ∀ f h, f < h → 8 + long f ≤ 24 + 32 * h

/-- On a view with a seed, a certificate passes just if it names T parties of the table, holds their keys and nothing else, each key
passes, and seed and tail are those that the keys open. -/
def Verified : Prop := ∀ (S : Side) view A (c : Cert), S.table view = some A → A.Sound → c.fields.length < 2 ^ 32 → ∀ v,
  S.verify S.epoch view c = some v ↔ ∃ keys x, v = some x ∧ (∀ j ∈ parties c.voters, j ≤ A.n) ∧
    (parties c.voters).length = quorum A.n ∧ keys.map List.length = (parties c.voters).map A.len ∧ keys.flatten = c.fields ∧
    (∀ y ∈ (parties c.voters).zip keys, A.check view y.1 y.2) ∧ A.opens view (parties c.voters) keys = some x ∧
    c.seed = some x.1 ∧ c.tail = x.2

/-- Votes of T or more distinct members that pass on one view give a certificate of that view, which lies within the
bounds of the codec and passes. With a seed it names the T lowest voters and holds the keys of their fields. -/
def Assembled : Prop := ∀ (S : Side) view (l : List (ℕ × Bytes)), (∀ A, S.reads = .table A → A.Sound ∧ A.n = S.members) →
  1 ≤ S.members → (l.map (·.1)).Nodup → quorum S.members ≤ l.length → (∀ x ∈ l, S.Passes S.epoch view x.1 x.2) →
  ∃ c, S.assemble (l.map fun x => (x.1, some x.2)) = .ok (c, view) ∧ c.Fits S.members ∧
    S.verify S.epoch view c = some (c.seed.map (·, c.tail)) ∧
    (c.seed.isSome → parties c.voters = ((l.map (·.1 + 1)).insertionSort (· ≤ ·)).take (quorum S.members) ∧
      ∃ keys : List Bytes, keys.flatten = c.fields ∧
        List.Forall₂ (fun j k => ∃ x ∈ l, j = x.1 + 1 ∧ field x.2.length view k = some x.2) (parties c.voters) keys)

/-- The record stays within its bound and takes in the new value alone. The floor and each parent in use at or above it
stay. All rounds from the floor on stay while fewer than 65,536 are held. The newest 256 rounds always stay. -/
def Kept : Prop := ∀ (V : Type) (r : Record V) a v, r.Good → (r.put a v).Good ∧
  (∀ x ∈ (r.put a v).held, x = (a, v) ∨ (x ∈ r.held ∧ x.1 ≠ a)) ∧
  ∀ x, (x = (a, v) ∨ (x ∈ r.held ∧ x.1 ≠ a)) →
    ((r.floor ≤ x.1 ∧ (r.held.length < 65536 ∨ x.1 = r.floor ∨ x.1 = r.tested ∨ x.1 = r.built)) ∨
      (((a, v) :: r.held.filter (·.1 ≠ a)).filter (x.1 < ·.1)).length < 256) → x ∈ (r.put a v).held

/-- Take a certificate with the keys of the list's signers and fields of size bytes with room for long keys, or one with
no seed and no keys. If arrange gives bytes, then each part is the signer's field less its view, with its signature. It
gives them if no other bytes of the keys look like the start of long ones (Plain). The list then begins behind the
certificate less its keys, and restore undoes arrange if long keys have a byte behind the first 32 that is not zero. A
cheater can choose keys that fail Plain, and honest keys fail it by chance. The relay then sends the certificate whole. -/
def Undone : Prop := ∀ (size n view : ℕ) (c : Cert) (l : Bytes) (list : _root_.Consensus.Cert) (keys : List Bytes),
  8 ≤ size → c.Fits n → Refine.Chain.Listed n list.length l list → keys.length = list.length →
  keys.flatten = c.fields → (∀ j ∈ parties c.voters, j ≤ n) →
  (if c.seed.isSome then 8 + long (faults n) ≤ size ∧ parties c.voters = list.map (·.1 + 1) ∧ ∀ k ∈ keys, Shaped n k
    else ∀ k ∈ keys, k = []) →
  let arranged := { c with fields := [] }.bytes ++ l.take (head n) ++
    (keys.zip list).flatMap fun x => ((field size view x.1).getD []).drop 8 ++ x.2.2
  (∀ a ∈ arrange (size - 8 + 3309) n (c.bytes ++ l), a = arranged) ∧
  ((c.seed.isSome → Plain n keys.length c.fields) → arrange (size - 8 + 3309) n (c.bytes ++ l) = some arranged ∧
    before n arranged = some { c with fields := [] }.bytes.length ∧
    ((∀ k ∈ keys, 32 < k.length → ∃ x ∈ k.drop 32, x ≠ 0) → restore (size - 8 + 3309) n arranged = some (c.bytes ++ l)))

def Claim : Prop := Refines ∧ Tables ∧ (∀ _ : Ext, Reaches) ∧ Genuine ∧ Signed ∧ Verified ∧ Assembled ∧ Kept ∧ Undone

end Refine.ChainFields
