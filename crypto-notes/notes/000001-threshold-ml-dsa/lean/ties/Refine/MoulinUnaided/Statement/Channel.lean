import Refine.MoulinUnaided.Statement.Wire
import Rust.MoulinUnaided.Types
/-! # Rounds through the coordinator

A party's view of a session: its messages, the checks on each reply, the digest, echoes and pads. Then the coordinator's
work in a round, and the two drivers that run the steps of any session. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin Classical

/-- Why a call is refused: the code's own names for the checks of section 10, and Draw, Message and OutOfTurn, which are no checks of that section. -/
abbrev Abort := moulin_mpc.error.Abort
def check (a : Abort) (p : Prop) : Except Abort Unit := if p then .ok () else .error a

/-! ## Replies -/
/-- A reply, field by field: the common bytes, which are empty for a field that the reader does not read, the private
bytes, and for a new party the hash of what it does not read. -/
structure Landed where (fields : List Field) (parties : Parties) (common own : List Bytes) (rest : Option Bytes)
/-- The reply y as place j reads it, if it has the round's form. -/
def land (fs : List Field) (ps : Parties) (j : ℕ) (y : Bytes) : Option Landed :=
  let read (f : Field) := if f.ReadBy ps j then f.common ps else []
  let front := fs.flatMap read ++ if ps.IsNew j then [.bytes 64] else []
  let c := len front
  if c ≤ y.length ∧ Fits front (y.take c) ∧ Fits (fs.flatMap (·.own ps j)) (y.drop c) then
    some ⟨fs, ps, cut (fs.map fun f => len (read f)) y, cut (fs.map fun f => len (f.own ps j)) (y.drop c),
      if ps.IsNew j then some ((y.take c).drop (c - 64)) else none⟩
  else none
namespace Landed
variable (O : Calls) (l : Landed)
/-- The listed entry of the sender at place j in field i. -/
def entry (i j : ℕ) : Bytes := match l.fields[i]? with
  | some f => let s := l.parties.places f.src
    (cut (s.map fun k => len (f.entryOf l.parties k)) (l.common.getD i [])).getD (s.idxOf j) []
  | none => []
/-- The values modulo m in the common bytes of field i. -/
def values (m i : ℕ) : List (ZMod m) := readMod m (l.common.getD i [])
/-- The common bytes of the fields that go to S alone, or of the others. -/
def toward (signers : Bool) : Bytes :=
  ((l.fields.zip l.common).filter fun x => (x.1.dst = .signers) = signers).flatMap (·.2)
def restHash : Bytes := l.rest.getD (O.digest "rest" [l.toward true])
/-- The common part as a new party gets it. -/
def thinned : Bytes := l.toward false ++ l.restHash O
/-- The digest after this reply. In a resharing old and new parties hash the thin form alike. -/
def digest (dg : Bytes) : Bytes :=
  O.digest "view" (if l.parties.reshare then [dg, l.toward false, l.restHash O] else [dg, l.common.flatten])
end Landed

/-! ## A party's channel -/
/-- The parties, this place, the pair keys by place, sid and the digest, the parts of the task until sid is fixed, the
number of the next round to leave, and the CRS seed of the stored share.
The coordinator has party unset, holds no key and adds no pad. -/
structure Chan where
  (parties : Parties) (place : ℕ) (key : ℕ → Bytes) (sid dg : Bytes) (party : Bool) (task : Option (List Bytes))
  (next : ℕ) (crs : Option Bytes)
/-- The fields of a round, with this party's entry for each. -/
structure Round where (fields : List Field) (data : List Bytes)
namespace Chan
variable (O : Calls) (ch : Chan)
def tag (title : Bytes) (i j : ℕ) (x : Bytes) : Bytes :=
  (O.prf (ch.key (if i = ch.place then j else i)) (purpose "echo")
    [title, ch.parties.number i, ch.parties.number j, ch.dg, x]).first 32
/-- The message: the fields that this place sends, each echo followed by its tags. -/
def message (r : Round) : Bytes := (r.fields.zip r.data).flatMap fun (f, x) =>
  if ch.place ∈ ch.parties.places f.src then x ++ match f.route with
    | .echo title => (ch.parties.others f.dst ch.place).flatMap fun j => ch.tag O title ch.place j x
    | _ => []
  else []
/-- The channel once a round has left. -/
def sent : Chan := { ch with next := (ch.next + 1) % 2 ^ 16 }
/-- Moves the digest on. The first reply lists nonces of 64 bytes, which fix sid. -/
def absorb (l : Landed) : Chan :=
  let ch := match ch.task with
    | some t => let c := l.common.getD 0 []
      let sid := O.digest "sid" (t ++ cut (List.replicate (c.length / 64) 64) c)
      { ch with sid := sid, dg := sid, task := none }
    | none => ch
  { ch with dg := l.digest O ch.dg }
/-- Takes the reply to the round r: C3, then C2, then C4, and only then the digest. -/
def receive (r : Round) (y : Bytes) : Except Abort (Landed × Chan) := do
  let some l := land r.fields ch.parties ch.place y | .error .Form
  let ps := ch.parties; let j := ch.place
  check .OwnEntry (∀ i f, r.fields[i]? = some f → f.Lists → j ∈ ps.places f.src → f.ReadBy ps j →
    l.entry i j = r.data.getD i [])
  check .Echo (∀ i f title, r.fields[i]? = some f → f.route = .echo title → j ∈ ps.places f.dst →
    l.own.getD i [] = (ps.others f.src j).flatMap fun k => ch.tag O title k j (l.entry i k))
  pure (l, ch.absorb O l)
/-- The stream that this place and place j share for a purpose and an input. -/
def shared (s : String) (input : List Bytes) (j : ℕ) : Stream :=
  O.prf (ch.key j) (purpose s) ([ch.parties.number (min ch.place j), ch.parties.number (max ch.place j)] ++ input)
/-- The zero-share of n values modulo m. -/
def zero (s : String) (input : List Bytes) (m n : ℕ) : Fin n → ZMod m :=
  if ch.party then ((ch.parties.others .signers ch.place).map fun j =>
    let x := filled m n (ch.shared O s input j); if ch.place < j then x else -x).sum else 0
/-- The values v under the zero-share. -/
def pad {m : ℕ} (s : String) (input : List Bytes) (v : List (ZMod m)) : List (ZMod m) :=
  List.ofFn fun i => v[i] + ch.zero O s input m v.length i
end Chan

/-! ## The coordinator's round -/
/-- The messages that have come, by place. -/
structure Gather where (fields : List Field) (parties : Parties) (came : ℕ → Option Bytes)
namespace Gather
variable (g : Gather)
def owing : List ℕ := (g.parties.places (senders g.fields)).filter fun j => g.came j = none
def take (j : ℕ) (y : Bytes) : Except Abort Gather := do
  check .Message (j ∈ g.owing ∧ Fits (g.fields.flatMap (·.sent g.parties j)) y)
  pure { g with came := Function.update g.came j (some y) }
/-- What place j sent in field i. -/
def piece (i j : ℕ) : Bytes := (cut (g.fields.map fun f => len (f.sent g.parties j)) ((g.came j).getD [])).getD i []
/-- The sum over the senders of vector k of field i, modulo its modulus if it has one. -/
def sum (i : ℕ) (f : Field) (k : ℕ) (v : Form) : List ℕ := List.ofFn fun n : Fin v.count =>
  let s := ((g.parties.places f.src).map fun j =>
    (v.read ((cut (f.entry.map Form.len) (g.piece i j)).getD k [])).getD n 0).sum
  if v.modulus = 0 then s else s % v.modulus
/-- The sums of the engine's products, if the round holds them. -/
def products : List ℕ := (g.fields.zipIdx.findSome? fun (f, i) => match f.route, f.entry with
  | .products .., v :: _ => some (g.sum i f 0 v) | _, _ => none).getD []
variable (handed : List (List Fp))
/-- The common bytes of field i. handed holds what the products decode to: opened values, then each signer's. -/
def common (i : ℕ) (f : Field) : Bytes := match f.route with
  | .listed | .echo _ => (g.parties.places f.src).flatMap fun j => (g.piece i j).take (len (f.entryOf g.parties j))
  | .summed => f.entry.zipIdx.flatMap fun (v, k) => pack (v.summed (g.parties.places f.src).length).bits (g.sum i f k v)
  | .handed => []
  | .products .. => packMod (handed.getD 0 [])
/-- Its private bytes for place j. -/
def own (j i : ℕ) (f : Field) : Bytes :=
  let each (skip size : ℕ → ℕ) := if j ∈ g.parties.places f.dst then (g.parties.others f.src j).flatMap fun k =>
    ((g.piece i k).drop (skip k + size k * (g.parties.others f.dst k).idxOf j)).take (size k) else []
  match f.route with
  | .listed | .summed => []
  | .echo _ => each (fun k => len (f.entryOf g.parties k)) fun _ => 32
  | .handed => each (fun _ => 0) fun k => len (f.entryOf g.parties k)
  | .products .. => if j + 1 < handed.length then packMod (handed.getD (j + 1) []) else []
def landed : Landed := ⟨g.fields, g.parties, g.fields.zipIdx.map fun (f, i) => g.common handed i f, g.fields.map fun _ => [], none⟩
/-- The whole reply to place j. -/
def reply (O : Calls) (j : ℕ) : Bytes :=
  (if ¬ g.parties.IsNew j then (g.landed handed).common.flatten
    else if 0 < g.parties.new then (g.landed handed).thinned O else []) ++
    g.fields.zipIdx.flatMap fun (f, i) => g.own handed j i f
end Gather

/-! ## The drivers -/
/-- What a session does next. In store the party first stores the bytes y durably. -/
inductive Next | round (r : Round) | store (y : Bytes) (r : Round) | last (r : Round) | done
/-- The steps of one kind of session, on its state σ, with the results of a party and of the coordinator. -/
structure Session (σ A B : Type) where
  step : Chan → σ → Landed → Except Abort (Next × Chan × σ)
  handOut : Chan → σ → List ℕ → List (List Fp)
  atParty : σ → Except Abort A
  atCoordinator : σ → Except Abort B
inductive Step (A : Type) | send (y : Bytes) | listen | store (y z : Bytes) | last (y : Bytes) | done (a : A)
variable {σ A B : Type} (O : Calls) (S : Session σ A B)
/-- A party that awaits the reply to a round. -/
structure Party (σ : Type) where (ch : Chan) (state : σ) (waiting : Round)
/-- One call of a party on the bytes y. The state none is a party whose session is over, by an abort or at its end. -/
def Party.round : Option (Party σ) → Bytes → Except Abort (Step A) × Option (Party σ)
  | none, _ => (.error .OutOfTurn, none)
  | some p, y => match p.ch.receive O p.waiting y >>= fun (l, ch) => S.step ch p.state l with
    | .error a => (.error a, none)
    | .ok (.round r, ch, s) =>
      (.ok (if ch.place ∈ ch.parties.places (senders r.fields) then .send (ch.message O r) else .listen),
        some ⟨ch.sent, s, r⟩)
    | .ok (.store x r, ch, s) =>
      if ch.place ∈ ch.parties.places (senders r.fields) then (.ok (.store x (ch.message O r)), some ⟨ch.sent, s, r⟩)
      else (.error .OutOfTurn, none)
    | .ok (.last r, ch, _) => (.ok (.last (ch.message O r)), none)
    | .ok (.done, _, s) => (.done <$> S.atParty s, none)
/-- The session S, where a party begins each step with the test that its reference string is ready (C1), and a refusal ends the
session. The pools of Glaze do so, but for the bound form, which tests first and goes on. The sessions of this folder test before the step and wait (PartyWaits). -/
def Session.guarded (ready : Prop) : Session σ A B :=
  { S with step := fun ch s l => do check .Task (ch.party → ready); S.step ch s l }
/-- A party's first message. -/
def begin (ch : Chan) (s : σ) (r : Round) : Except Abort (Party σ × Bytes) := do
  check .OutOfTurn (ch.place ∈ ch.parties.places (senders r.fields)); pure (⟨ch.sent, s, r⟩, ch.message O r)
/-- The coordinator with its open round, which is none once the session is over. After a last round no reply leaves. -/
structure Coordinator (σ : Type) where (ch : Chan) (state : σ) (gather : Option Gather) (last : Bool)
structure Turn (B : Type) where (readers : List ℕ) (reply : ℕ → Bytes) (done : Option B)
def opens (ch : Chan) (s : σ) (fs : List Field) : Coordinator σ := ⟨ch, s, some ⟨fs, ch.parties, fun _ => none⟩, false⟩
namespace Coordinator
variable (c : Coordinator σ)
def owing : List ℕ := (c.gather.map Gather.owing).getD []
def take (j : ℕ) (y : Bytes) : Except Abort Unit × Coordinator σ := match c.gather with
  | none => (.error .OutOfTurn, c)
  | some g => match g.take j y with
    | .ok g => (.ok (), { c with gather := some g })
    | .error a => (.error a, c)
def close : Except Abort (Turn B) × Coordinator σ := match c.gather with
  | none => (.error .OutOfTurn, c)
  | some g => if g.owing ≠ [] then (.error .OutOfTurn, c) else
    let handed := S.handOut c.ch c.state g.products; let l := g.landed handed
    let turn := Turn.mk (if c.last then [] else g.parties.places (readers g.fields)) (g.reply handed O)
    let opened (r : Round) (ch : Chan) : Gather := ⟨r.fields, ch.parties, fun _ => none⟩
    match S.step (c.ch.absorb O l) c.state l with
    | .error a => (.error a, { c with gather := none })
    | .ok (.round r, ch, s) | .ok (.store _ r, ch, s) => (.ok (turn none), ⟨ch, s, some (opened r ch), false⟩)
    | .ok (.last r, ch, s) => (.ok (turn none), ⟨ch, s, some (opened r ch), true⟩)
    | .ok (.done, ch, s) => ((fun b => turn (some b)) <$> S.atCoordinator s, ⟨ch, s, none, c.last⟩)
end Coordinator
end Refine.MoulinUnaided.Wire
