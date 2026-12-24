import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Links
import Seed.Statement.SessionKem

/-!
# Votes and openings on a session's table

The session ends with a table, and votes and openings read it. The claims say that the table a member ends with is well
formed, and that on each well-formed table Voter::new and Voter::field give the keys that the party derives,
Row::check tests a field as the machine's table does, and Row::open_seed gives the opened value with its seed. They
then read these calls in the session's games: the derived keys are those that the call vote shows, and an opening to
another value or seed, a party with no true field, and a false field each lie within the union of two of the games' events, so each has the sum of two of the
games' bounds. Last, the true table of the session's game is the table of Seed.Setup for the dealing whose
polynomials are the true families, so the claims of Refine.Seed.Statement.Table read it too, with the same values.

What stays outside. (1) The events speak of any table of the code that holds a final table of the game (TableIs), under
outside calls of which H(key; ·), H(pad; ·) and H(seed; ·) alone answer as the game's draw. That a table which a run of
the code certifies is final in the game, through its digests, streams, weights, draws and signatures, is not claimed
here, nor that the root binds the table's bytes, which is the part of Tree and Parse. (2) A verifier that holds a head
and reads one row by Row::from_path is not in these claims. (3) A party's secret and its Decaps are the game's by a
premise (Holder), where the code derives both from one secret, and no claim says that the game's KEM is ML-KEM.
(4) The keys of an opening count only if H(pad; ·) was asked on them, so a verifier's calls count among the
adversary's. (5) No bound of secrecy is restated: a field is a function of derived keys and of answers of H(pad; ·).
(6) The dealing and the record that TrueHolds names mark each dealer and helper as forged, so the values carry over,
and the bounds and the completeness of Seed.Setup's game do not. (7) Voters come from Voter::new, the inner call of Voter::on, whose tests of name, place and join list are not played. Adversaries are classical.
-/

noncomputable section
namespace Refine.Seed.Bridge

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed.Session
open _root_.Seed (Kem)
open _root_.Seed.Session (Table Frame Kinds Pairs Point tag dom)
open _root_.Seed.Session.Real (Draws State Tab Record Of value derived trueTable family)

/-! ## Outside calls, and tables -/

/-- Pure functions for the session's calls, a voter's ML-KEM calls and H(seed; ·). -/
structure Calls where
  H : Session.Calls
  K : Kems
  seed : Dig → ℕ → List ℕ → Key
def CallsAre [varve.Ext] (O : Calls) : Prop := Session.CallsAre O.H ∧ KemsAre O.K ∧
  ∀ r view b, hash.seed r view b ⦃ o => key o = O.seed (dig r) view.val (Rust.nats b.val) ⦄

/-- The machine's table, with ciphertexts as bytes. -/
abbrev Made (st : setup.Setup) := Table (model st) (Dig × Finset F) (List ℕ)

variable {st : setup.Setup} (O : Calls)

/-- At least T parties deal, 2f + 1 helpers are listed if a party is missing and none otherwise, the T lowest dealers have
no offset, and each listed helper has a ciphertext of 1,568 bytes for each missing party. -/
def Formed (t : Made st) : Prop :=
  t.dealers ⊆ (model st).committee () ∧ t.listed ⊆ (model st).committee () ∧ st.t.val ≤ t.dealers.card ∧
  t.listed.card = (if others t = ∅ then 0 else 2 * st.f.val + 1) ∧
  (∀ v, ∀ j ∈ low st.t.val t.dealers, (t.entry v j 0).1 = 0) ∧
  ∀ j ∈ others t, ∀ h ∈ t.listed, ∃ c ∈ t.capsule j h, c.length = 1568
variable (st) in
/-- What a reader of a table's bytes tests: the head is well formed and the ciphertexts are whole. -/
def Accepted (x : table.Table) : Prop :=
  HeadOk st x.head ∧ x.capsules.length = 1568 * x.head.missing.length * x.head.helpers.length

/-- H(pad; ·) does not read the process, so any one names it. -/
def nobody : Process := ⟨0, 0, 0⟩
variable (st) in
def pads : Dig × Finset F → (v : Session.Rows st) → F → F → Key → (model st).Pair v := (env O.H st nobody).pad
/-- Decaps under the party's lasting key, or zero if it refuses. -/
def decaps (id : setup.Identity) (c : List ℕ) : Key :=
  (O.K.decaps (O.K.expanded (O.K.kemSeed (Rust.nats id.secret.val))) c).getD 0
/-- The key that party j derives at the place h: from its own secret at 0, and else from the ciphertext there. -/
def keyOf (id : setup.Identity) (t : Made st) (v : Session.Rows st) (j h : F) : Key :=
  O.H.key t.run.1 (v.val + 1) j.val h.val (if h = 0 then key id.own else ((t.capsule j h).map (decaps O id)).getD 0)
/-- The field of party j with the keys ks: a dealer's key at 0, or for a missing party the set of the first f + 1 listed
helpers whose key fits, then their keys. None if fewer fit. -/
def fieldOf (t : Made st) (v : Session.Rows st) (j : F) (ks : F → Key) : Option (List ℕ) :=
  if j ∈ t.dealers then some (keyBytes (ks 0)) else if j ∈ others t then
    let fit := (rising t.listed).filter fun h => tag t.coin (pads st O t.run v j h (ks h)) = (t.entry v j h).2
    if st.f.val + 1 ≤ fit.length then
      some (setBytes ((fit.take (st.f.val + 1)).map ZMod.val) ++ (fit.take (st.f.val + 1)).flatMap fun h => keyBytes (ks h))
    else none
  else none
/-- The value that the fields of T rising voters open against the machine's table, or none if one does not pass. -/
def openedBy (t : Made st) (hd : table.Head) (v : Session.Rows st) (voters : List U16)
    (fields : List (alloc.vec.Vec U8)) : Option ((model st).Pad v) :=
  if voters.length = st.t.val ∧ fields.length = st.t.val ∧ voters.Pairwise (·.val < ·.val) ∧
      ∀ k < voters.length, (shows O.H nobody t hd v voters[k]! fields[k]!.val).isSome then
    let dec (j : F) := (decodeField st hd voters[voters.findIdx (pt · = j)]! fields[voters.findIdx (pt · = j)]!.val).getD (∅, 0)
    some (Table.opened (τ := types st) t (pads st O) v (pts voters) (fun j => (dec j).1) fun j => (dec j).2)
  else none

/-! ## The calls on a well-formed table -/

/-- The table that a member ends with is well formed, and a table of the code that holds a well-formed one is accepted. -/
def Ends : Prop := ∀ (H : Session.Calls) st,
  (∀ π m t, Reached H st π m → m.table = some t → Formed t) ∧
  ∀ (t : Made st) x, SetupOk st → Formed t → TableIs H t x → Accepted st x

/-- A table read from bytes is accepted, and holds a well-formed table of the machine. Refine.Seed.Reading says which bytes
give a table. -/
def FromBytes [varve.Ext] : Prop := ∀ H : Session.Calls, DigestsAre H.toDigests → ∀ st root (b : Slice U8),
  SetupOk st → 2 * b.length ≤ Usize.max → table.Table.from_bytes st root b ⦃ r =>
    ∀ x ∈ r, Accepted st x ∧ ∃ t : Made st, Formed t ∧ TableIs H t x ⦄

/-- Each row tests fields on any bytes as the machine's table does, and opens the value of T fields with H(seed; ·) of its
head. -/
def Reads [varve.Ext] : Prop := ∀ O st (t : Made st) x, CallsAre O → SetupOk st → Formed t → TableIs O.H t x →
  ∀ v : Session.Rows st, ∃ rw ∈ x.rows.val[v.val]?, rw.u.val = v.val + 1 ∧
    (∀ view j b, table.Row.check rw st x.head view j b ⦃ o => (∀ y ∈ o, Reduced y.val) ∧ o.map (fun y => fvs y.val) =
      if rowOfView st.plan view.val = some (v.val + 1) then shows O.H nobody t x.head v j b.val else none ⦄) ∧
    ∀ view voters fields, table.Row.open_seed rw st x.head view voters fields ⦃ o => (∀ y ∈ o, Reduced y.2.val) ∧
      o.map (fun y => (key y.1, fvs y.2.val)) = if rowOfView st.plan view.val = some (v.val + 1) then
        (openedBy O t x.head v voters.val fields.val).map fun y =>
          (O.seed t.run.1 view.val (packF (List.ofFn (n := 21) y.1)), padList y)
      else none ⦄

/-- On the table's ciphertexts Voter::new gives a voter, whose field on each view that reads a row is the field of the
keys that the party derives. -/
def Votes [varve.Ext] : Prop := ∀ O st (t : Made st) x, CallsAre O → SetupOk st → Formed t → TableIs O.H t x →
  ∀ id (j : U16) (c : Slice U8), j.val < 3329 → c.val = x.capsules.val →
    table.Voter.new id j x.head c ⦃ r => ∃ vt ∈ r, ∀ v : Session.Rows st, ∀ rw ∈ x.rows.val[v.val]?, ∀ view,
      table.Voter.field vt st x.head rw view ⦃ o => o.map octets =
        if rowOfView st.plan view.val = some (v.val + 1) then fieldOf O t v (pt j) (keyOf O id t v (pt j)) else none ⦄ ⦄

/-- A field made from the keys ks shows, if it passes, the point that some passing set of these keys gives; and if some
set of these keys passes, the party has a field and it passes. -/
def Fields : Prop := ∀ O st (t : Made st) x v (j : U16) ks, SetupOk st → Formed t → TableIs O.H t x → j.val < 3329 →
  (∀ b : List U8, fieldOf O t v (pt j) ks = some (Rust.nats b) → ∀ y ∈ shows O.H nobody t x.head v j b,
    ∃ J, Table.Passes (τ := types st) t (pads st O) v (pt j) J ks ∧
      y = padList (Table.read (τ := types st) t (pads st O) v (pt j) J ks)) ∧
  (pt j ∈ (model st).committee () → (∃ J, Table.Passes (τ := types st) t (pads st O) v (pt j) J ks) →
    ∃ l ∈ fieldOf O t v (pt j) ks, ∀ b : List U8, Rust.nats b = l → (shows O.H nobody t x.head v j b).isSome)

/-! ## The calls in the session's games -/

section Games
variable {Pr G Col : Type} {A : Kinds} {k : ℕ} {w : Frame (model st) Pr A Key G Col k} (ct : A.Ct → List ℕ)
  (z : Draws w Dig Key) (σ : State w Dig)

/-- The game's table, with each ciphertext as the bytes that ct gives. -/
def down (t : Tab w Dig) : Made st :=
  ⟨t.s, (t.run, ∅), t.dealers, t.listed, t.coin, fun j h => (t.capsule j h).map ct, t.entry⟩
/-- H(key; ·), H(pad; ·) and H(seed; ·) answer as the draw z. -/
def Answers : Prop :=
  (∀ r (v : Session.Rows st) (j h : F) κ, O.H.key r (v.val + 1) j.val h.val κ = z.key r v j h κ) ∧
  (∀ r v j h κ, pads st O r v j h κ = z.pad r.1 v j h κ) ∧
  ∀ r (u : ViewN) (y : Fin 21 → F), O.seed r u.val (packF (List.ofFn y)) = z.seed r u y
variable (w) in
/-- The identity holds the game's secret of party a, and its Decaps is the game's on whole ciphertexts. -/
def Holder (id : setup.Identity) (a : Party) : Prop :=
  key id.own = w.lasting a ∧ ∀ c, (ct c).length = 1568 → decaps O id (ct c) = w.decaps (.inr a) c
/-- The outside calls X return, their H(key; ·), H(pad; ·) and H(seed; ·) answer as z, and the code's table x is accepted and
holds the table t, which became final beside at most f corrupt parties. -/
def Final (X : varve.Ext) (t : Tab w Dig) (x : table.Table) : Prop :=
  @CallsAre X O ∧ Answers O z ∧ (t, true) ∈ σ.fixed ∧ TableIs O.H (down ct t) x ∧ Accepted st x
variable (st) in
/-- Party j's voter gives a field on the view, which the row's test passes with the point y. -/
def Shows (X : varve.Ext) (id : setup.Identity) (j : U16) (x : table.Table) (rw : table.Row) (view : U64)
    (y : List F) : Prop := ∃ vt b o, @table.Voter.new X id j x.head (alloc.vec.Vec.deref x.capsules) = .ok (some vt) ∧
  @table.Voter.field X vt st x.head rw view = .ok (some b) ∧
  @table.Row.check X rw st x.head view j (alloc.vec.Vec.deref b) = .ok (some o) ∧ fvs o.val = y

variable [Fintype Pr]
/-- Under a final table the code opens fields whose keys H(pad; ·) was asked on, to another value than P_v(0) for the row v
that the view reads, or to another seed than the game's real seed of the view. -/
def OtherOpening : Prop := ∃ X O t x, Final O ct z σ X t x ∧ ∃ rw ∈ x.rows.val, ∃ (view : U64) (voters : Slice U16)
    (fields : Slice (alloc.vec.Vec U8)) (o : Array U8 32#usize × alloc.vec.Vec U16),
  let v := (model st).row (v64 view.val)
  @table.Row.open_seed X rw st x.head view voters fields = .ok (some o) ∧
  (∀ i < voters.length, ∀ J ∈ decodeField st x.head voters.val[i]! fields.val[i]!.val, ∀ h ∈ J.1,
    (t.run, v, pt voters.val[i]!, h, J.2 h) ∈ σ.asked) ∧
  ¬ ∃ r D, Of z σ r D t ∧ fvs o.2.val = padList (value σ r D v 0) ∧
    key o.1 = z.seed (z.hash (.run r)) (v64 view.val) (value σ r D v 0).1
/-- Under a final table an uncorrupted party's voter gives no field that passes with P_v(j), on a view that reads the
row. -/
def NoVote : Prop := ∃ X O t x, Final O ct z σ X t x ∧ ∃ (j : U16) (id : setup.Identity), ∃ rw ∈ x.rows.val,
  ∃ view : U64, 1 ≤ j.val ∧ j.val ≤ st.n.val ∧ (model st).party () (pt j) ∉ σ.book.corrupt ∧
    Holder O w ct id ((model st).party () (pt j)) ∧ rowOfView st.plan view.val = some rw.u.val ∧
    ¬ ∃ r D, Of z σ r D t ∧ Shows st X id j x rw view (padList (value σ r D ((model st).row (v64 view.val)) (pt j)))
/-- Under a final table a party's voter, corrupt or not, gives a field that passes with another point than P_v(j). -/
def FalseVote : Prop := ∃ X O t x, Final O ct z σ X t x ∧ ∃ (j : U16) (id : setup.Identity), ∃ rw ∈ x.rows.val,
  ∃ (view : U64) (y : List F), 1 ≤ j.val ∧ j.val ≤ st.n.val ∧ Holder O w ct id ((model st).party () (pt j)) ∧
    Shows st X id j x rw view y ∧
    ¬ ∃ r D, Of z σ r D t ∧ y = padList (value σ r D ((model st).row (v64 view.val)) (pt j))

/-! ## The true table as a table of Seed.Setup -/

/-- Row v + 1 of Seed.Setup's rows is row v of the machine's. -/
def liftPairs (y : Pairs (model st)) (u : RowN) : (setupOf Unit st).Pair u :=
  let v : Session.Rows st := .ofNat _ (u.val - 1)
  (((y v).1.1, fun i => if h : i.val < (model st).t v then (y v).1.2 ⟨i.val, h⟩ else 0), (y v).2)
variable (r : w.τ.Run) (D : Record w Dig)
/-- The dealing whose dealers are the counted ones, each with its true family, and whose base is the T lowest. -/
def dealOf : (setupOf Unit st).Deal where
  dealers := dom (p := model st) () D.1
  base := low st.t.val (dom (p := model st) () D.1)
  forged := dom (p := model st) () D.1
  poly i l := let y := ((D.1 i).map fun d => family σ r i d l).getD 0; (liftPairs y.1, y.2)
/-- The record of the listed files, with the keys that Decaps gives on their ciphertexts. -/
def fixOf : (setupOf Unit st).Fix Key where
  listed := dom (p := model st) () D.2
  forged := dom (p := model st) () D.2
  capsule j h := ((D.2 h).bind (· j)).map fun y => w.decaps (.inr ((model st).party () j)) y.1
  file u j h := liftPairs ((((D.2 h).bind (· j)).map (·.2)).getD 0) u
variable (w) in
/-- The draw of Seed.Setup that holds the code's hashes under the run and the parties' secrets. -/
def drawOf (run : Dig) : (setupOf Unit st).Draws Key Key where
  secret | .own a => w.lasting a | .capsule .. => 0
  part _ _ := 0
  coef _ _ _ := 0
  key _ u j h κ := O.H.key run u.val j.val h.val κ
  pad _ u j h κ := pairOf _ (O.H.pad run u.val j.val h.val κ (padLen st.plan u.val + 21))
  seed _ u y := O.seed run u.val (packF (List.ofFn (n := 21) y))
  freshSeed _ _ := 0
  freshTail _ _ := 0
end Games

/-- The keys that a party derives are the game's derived keys, at each place that a field may name. The call vote shows
this key on the table's ciphertext there, or on any ciphertext at 0, for a run with the table's digest, unless the game's rule refuses the vote. -/
def Shown : Prop := ∀ O st (Pr G Col : Type) A k (w : Frame (model st) Pr A Key G Col k) ct (z : Draws w Dig Key)
  (t : Tab w Dig) id j, Answers O z → Formed (down ct t) → Holder O w ct id ((model st).party () j) →
  ∀ v h, h = 0 ∨ (j ∈ others (down ct t) ∧ h ∈ t.listed) →
    keyOf O id (down ct t) v j h = derived z t.run t.s v j h (t.capsule j h)

open _root_.Seed.Session.Real in
/-- The code's three events lie within the game's, for ciphertexts of at most 1,568 bytes and the code's order. -/
def Events : Prop := ∀ st, SetupOk st → ∀ (Pr G Col : Type) [Fintype Pr] A k (w : Frame (model st) Pr A Key G Col k) ct
  (z : Draws w Dig Key) (σ : State w Dig), w.base.low = low → (∀ c, (ct c).length ≤ 1568) →
  (OtherOpening ct z σ → OtherValue z σ ∨ FalseTable z σ) ∧
  (NoVote ct z σ → (NoField z σ ∨ FalseTable z σ) ∨ FalseField z σ) ∧ (FalseVote ct z σ → FalseField z σ ∨ FalseTable z σ)

/-- The premises on outside calls can be met on each draw: calls that give the values of some O give, with other hashes,
the answers of z, with the same ML-KEM and a party's secret as its seed. -/
def Meets : Prop := ∀ (X : varve.Ext) O, @CallsAre X O → ∀ st, SetupOk st → ∀ (Pr G Col : Type) A k
  (w : Frame (model st) Pr A Key G Col k) (z : Draws w Dig Key), ∃ X' O', @CallsAre X' O' ∧ Answers O' z ∧
    O'.K.expanded = O.K.expanded ∧ O'.K.decaps = O.K.decaps ∧ O'.K.kemSeed = id

/-- In each state that the game reaches, the true table of a record is well formed, if ct gives the ciphertexts of the
listed files their 1,568 bytes. For such a ct the events have content if it also gives distinct ciphertexts distinct bytes, as Held asks. -/
def TrueFormed : Prop := ∀ st (Pr G Col : Type) [Fintype Pr] A k (w : Frame (model st) Pr A Key G Col k) ct
  (z : Draws w Dig Key) rule (xs : List (_root_.Seed.Session.Real.Call w Dig)) r D, w.base.low = low →
  let σ := xs.foldr (fun x σ => _root_.Seed.Session.Real.step z σ rule x) {}
  σ.record r = some D → (∀ h, ∀ y ∈ D.2 h, ∀ j, ∀ u ∈ y j, (ct u.1).length = 1568) → Formed (down ct (trueTable z σ r D))

/-- The premises of the events can be met together. If ct gives distinct ciphertexts distinct bytes, each well-formed final
table is held by a table of the code, beside an identity that holds the secrets of any one party. -/
def Held : Prop := ∀ st, SetupOk st → ∀ (Pr G Col : Type) A k
  (w : Frame (model st) Pr A Key G Col k) ct (z : Draws w Dig Key) (σ : State w Dig) t a, Function.Injective ct →
  (∀ c, ∀ y ∈ ct c, y < 256) → (t, true) ∈ σ.fixed → Formed (down ct t) →
  ∃ X O x id, Final O ct z σ X t x ∧ Holder O w ct id a

open _root_.Seed.Session.Real in
/-- Sums of two bounds of Seed.Session.Real.KClaim, for the code's openings and votes. -/
def Bounds : Prop := ∀ st, SetupOk st → ∀ (Pr G Col L Sd Cn EK DK Ct : Type) (k : ℕ) [Fintype L] [Fintype EK] [Fintype Ct]
  [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (w : Frame (model st) Pr (kinds L Sd Cn EK Ct) Key G Col k) (kem : Kem Sd Cn EK DK Ct Key) (ct : Ct → List ℕ) N B ε η γ,
  w.base.low = low → (∀ c, (ct c).length ≤ 1568) → w.Ok N B ε η → Spread kem γ → 2 * N < Fintype.card F →
  Fintype.card Dig ≤ Fintype.card (Point (model st) w.τ) → Fintype.card Dig ≤ Fintype.card (Col → F) →
  ∀ real (𝒜 : Prog (KCall w Dig) (KCall.Reply Key) Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .game (.round ..)) c → 𝒜.Calls (· matches .game (.hashPad ..)) n →
    𝒜.Calls (· matches .game (.hashWeigh ..)) l →
      let d := Frame.split (Pr := Pr) N B η l + collide Dig N q c + added real kem N q c γ 𝒜
      let e : ℝ := Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2
      kPlay real kem 𝒜 (fun _ _ z σ => OtherOpening ct z σ) ≤ (n + e) * ε + 2 * d ∧
      kPlay real kem 𝒜 (fun _ _ z σ => NoVote ct z σ) ≤ e * ε + 2 * d ∧
      kPlay real kem 𝒜 (fun _ _ z σ => FalseVote ct z σ) ≤ e * ε + 2 * d

/-- The join of the two setups. An accepted table of the code that holds the true table of a run meets the premises of
Refine.Seed.Statement.Table for the dealing of the true families and the record of the listed files, and, for
ciphertexts of at most 1,568 bytes, an identity that holds a party's secrets meets those of VoterMeets. The points of this dealing are the game's true values, and its
derived keys the game's. -/
def TrueHolds [varve.Ext] : Prop := ∀ O st (Pr G Col : Type) [Fintype Pr] A k (w : Frame (model st) Pr A Key G Col k) ct
  (z : Draws w Dig Key) (σ : State w Dig) r D x, CallsAre O → SetupOk st → Answers O z → w.base.low = low →
  let t := trueTable z σ r D
  let ω := drawOf O w t.run
  TableIs O.H (down ct t) x → Accepted st x →
    Oracles st (fun _ => t.run) x.head.run ω () ∧ HeadIs st x.head ω () (dealOf σ r D) (fixOf D) ∧
    (∀ rw ∈ x.rows.val, RowHolds st x.head rw ω () (dealOf σ r D) (fixOf D) ∧ OfHead st x.head rw) ∧
    ((∀ c, (ct c).length ≤ 1568) → ∀ id (j : U16), Holder O w ct id ((model st).party () (pt j)) →
      key id.own = ω.secret (.own ((setupOf Unit st).party () (pt j))) ∧
      CapsulesOpen O.K st id x.head x.capsules.val j ω () (fixOf D)) ∧
    ∀ (v : Session.Rows st) j,
      padList (_root_.Seed.Setup.point ω () (dealOf σ r D) (r32 (v.val + 1)) j) = padList (value σ r D v j) ∧
      ∀ h, h = 0 ∨ (h ∈ t.listed ∧ (t.capsule j h).isSome) →
        _root_.Seed.Setup.derived ω () (fixOf D) (r32 (v.val + 1)) j h = derived z t.run t.s v j h (t.capsule j h)

/-- All claims on votes and openings of a session's table. -/
def Claim : Prop :=
  Ends ∧ (∀ [varve.Ext], FromBytes ∧ Reads ∧ Votes ∧ TrueHolds) ∧ Fields ∧ Shown ∧ Events ∧ Meets ∧ TrueFormed ∧ Held ∧
    Bounds

end Refine.Seed.Bridge
