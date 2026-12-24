import Refine.Seed.Statement.Field
import Seed.Statement.Game

/-!
# The table and the votes refine the model

A session of the code is read as one session of the model's Seed.Setup: points are party numbers, a pad has a head
of 21 values and, on a keyed row, a tail of 205, a check value has 21 values, the coin 246, and the MAC is the
Hankel product of the coin on head and tail in turn. The hashes of src/hash.rs are the fields of the class Ext, so
the claims hold for every X : Ext; the premises that tie X to a draw ω of the model say that the oracles H(key; ·),
H(pad; ·) and H(seed; ·) of the model are the code's. The claims then say that the code tests a vote's field as the
model's Passes, gives the model's read, and opens the model's opened value and seed; and that on any well-formed setup, head and row, with the row under this head, the test of
a field never panics and gives what the row and the oracle say. A row serves the head under which it was made or read, and no other well-formed head
of this setup short of a collision of the hash of roots, which no claim bounds.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP Finset varve

/-! ## The model's setup for a session of the code -/

/-- Digests name runs, 32-byte strings are keys and seeds, views are 64-bit numbers, rows 32-bit numbers, and parties
are their numbers. The model's sessions are any type S, each of which a map run names by its run's digest. -/
abbrev Dig := Fin 48 → Fin 256
abbrev Key := Fin 32 → Fin 256
abbrev ViewN := Fin (2 ^ 64)
abbrev RowN := Fin (2 ^ 32)
abbrev Party := Fin 256

/-- Head and tail side by side, as the code lays a pad out. -/
def join (tl : ℕ) : ((Fin 21 → F) × (Fin tl → F)) →ₗ[F] (Fin (21 + tl) → F) where
  toFun y := Fin.append y.1 y.2
  map_add' x y := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' a x := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The model's setup of a session with n parties, f corrupt parties borne and threshold t, whose views read the
rows that rowOf gives and whose rows have tails of tailOf values. -/
def modelSetup (S : Type) (n f t : ℕ) (rowOf : ViewN → RowN) (tailOf : RowN → ℕ) : _root_.Seed.Setup F S ViewN RowN Party where
  row := rowOf
  committee _ := (Finset.range n).image fun i => ((i + 1 : ℕ) : F)
  party _ j := ⟨j.val % 256, Nat.mod_lt _ (by norm_num)⟩
  f _ := f
  T _ := t
  a := 21
  w := 21
  c := 246
  t := tailOf
  mac v g := (_root_.Seed.hankel 21 g).comp (join (tailOf v))

/-! ## The plan -/

/-- Keyed views below row u, as Plan::keyed_below counts them. -/
def keyedBelow (pl : setup.Plan) (u : ℕ) : ℕ :=
  if u ≤ pl.first.val then 0 else min ((u - pl.first.val - 1) / pl.every.val + 1) pl.count.val
/-- The rank of a keyed row. -/
def rankOf (pl : setup.Plan) (u : ℕ) : Option ℕ :=
  if keyedBelow pl u < pl.count.val ∧ pl.first.val + keyedBelow pl u * pl.every.val = u then some (keyedBelow pl u)
  else none
/-- The values of a pad of row u: 226 on a keyed row, else 21. -/
def padLen (pl : setup.Plan) (u : ℕ) : ℕ := if (rankOf pl u).isSome then 226 else 21
/-- The place of row u's pad among a party's pads. -/
def padAt (pl : setup.Plan) (u : ℕ) : ℕ := 21 * (u - 1) + 205 * keyedBelow pl u
/-- The number of rows. -/
def rowsOf (pl : setup.Plan) : ℕ := pl.views.val + pl.spare.val
/-- The row that a view reads (the specification's φ), or none. -/
def rowOfView (pl : setup.Plan) (u : ℕ) : Option ℕ :=
  if u = 0 then none else if u ≤ pl.views.val then some u else
    let x := u - pl.views.val + 15
    let a := if x < 32 then 0 else Nat.log 2 x - 4
    let s := 16 * a + x / 2 ^ a - 16
    if s < pl.spare.val then some (pl.views.val + 1 + s) else none
/-- The plan is in range, as Plan::valid tests. -/
def PlanOk (pl : setup.Plan) : Prop :=
  1 ≤ pl.views.val ∧ pl.views.val ≤ 2 ^ 20 ∧ pl.spare.val ≤ 960 ∧ pl.count.val ≤ 2 ^ 14 ∧
  1 ≤ pl.first.val ∧ pl.first.val ≤ 2 ^ 20 ∧ 1 ≤ pl.every.val ∧ pl.every.val ≤ 2 ^ 16 ∧
  (pl.count.val = 0 ∨ pl.first.val + (pl.count.val - 1) * pl.every.val ≤ pl.views.val)

/-- The model's setup of a session of the code, with sessions S. -/
def setupOf (S : Type) (st : setup.Setup) : _root_.Seed.Setup F S ViewN RowN Party :=
  modelSetup S st.n.val st.f.val st.t.val (fun u => ⟨((rowOfView st.plan u.val).getD 0) % 2 ^ 32, Nat.mod_lt _ (by norm_num)⟩)
    fun v => padLen st.plan v.val - 21

/-! ## Rust values as model values -/

/-- A number as a row or a view. -/
def r32 (n : ℕ) : RowN := ⟨n % 2 ^ 32, Nat.mod_lt _ (by norm_num)⟩
def v64 (n : ℕ) : ViewN := ⟨n % 2 ^ 64, Nat.mod_lt _ (by norm_num)⟩

/-- A digest, key or seed of the code. -/
def dig (a : Array U8 48#usize) : Dig := fun i => Rust.byte a.val[i.val]!
def key (a : Array U8 32#usize) : Key := fun i => Rust.byte a.val[i.val]!
/-- A party's number as a point. -/
def pt (j : U16) : F := fv j
/-- A set of parties as points. -/
def pts (l : List U16) : Finset F := (l.map pt).toFinset
/-- Values as a pair of pad and check value of a row with a tail of tl values: head, tail, then the check value or mask. -/
def pairOf (tl : ℕ) (l : List F) : ((Fin 21 → F) × (Fin tl → F)) × (Fin 21 → F) :=
  ((fun i => l.getD i.val 0, fun i => l.getD (21 + i.val) 0), fun i => l.getD (21 + tl + i.val) 0)
/-- A pad as values: head, then tail. -/
def padList {tl : ℕ} (y : (Fin 21 → F) × (Fin tl → F)) : List F := List.ofFn y.1 ++ List.ofFn y.2

/-! ## The world of the model that a table's run reads -/

section World
variable [varve.Ext] {S : Type} (st : setup.Setup)

/-- The code's hashes H(key; ·), H(pad; ·) and H(seed; ·) under the run r are the model's oracles of the draw ω in
session s. The pad oracle gives the pad, then its mask, for the row's length. -/
def Oracles (run : S → Dig) (r : Array U8 48#usize) (ω : (setupOf S st).Draws Key Key) (s : S) : Prop :=
  run s = dig r ∧
  (∀ (u : U32) (j h : U8) (κ : Array U8 32#usize),
    hash.key r u j h κ ⦃ k => key k = ω.key s (r32 u.val) (fv j) (fv h) (key κ) ⦄) ∧
  (∀ (u : U32) (j h : U8) (κ : Array U8 32#usize) (n : Usize), n.val = padLen st.plan u.val + 21 →
    hash.pad r u j h κ n ⦃ e => e.length = n.val ∧ Reduced e.val ∧
      pairOf (padLen st.plan (r32 u.val).val - 21) (fvs e.val) = ω.pad s (r32 u.val) (fv j) (fv h) (key κ) ⦄) ∧
  ∀ (view : U64) (b : Slice U8) (y : Fin 21 → F), Rust.nats b.val = pack12 (List.ofFn fun i => (y i).val) →
    hash.seed r view b ⦃ o => key o = ω.seed s (v64 view.val) y ⦄

/-- A head is well formed: dealers, missing parties and helpers rise within 1 to n, the
missing parties are the others, at least T parties deal, 2f + 1 helpers are listed if a party is missing and none
otherwise, and the coin has 246 values below 3329. -/
def HeadOk (hd : table.Head) : Prop :=
  let n := st.n.val
  hd.dealers.val.Pairwise (·.val < ·.val) ∧ (∀ j ∈ hd.dealers.val, 1 ≤ j.val ∧ j.val ≤ n) ∧
  Rust.nats hd.missing.val = (List.range' 1 n).filter (fun j => j ∉ Rust.nats hd.dealers.val) ∧
  hd.helpers.val.Pairwise (·.val < ·.val) ∧ (∀ j ∈ hd.helpers.val, 1 ≤ j.val ∧ j.val ≤ n) ∧
  st.t.val ≤ hd.dealers.length ∧ hd.helpers.length = (if hd.missing.length = 0 then 0 else 2 * st.f.val + 1) ∧
  hd.coin.length = 246 ∧ Reduced hd.coin.val

/-- The model's dealing D and record of files X, in session s of draw ω, are those that the head names: its dealers,
its base (the first T dealers), its listed helpers, and its coin. -/
def HeadIs (hd : table.Head) (ω : (setupOf S st).Draws Key Key) (s : S) (D : (setupOf S st).Deal)
    (X : (setupOf S st).Fix Key) : Prop :=
  HeadOk st hd ∧ D.dealers = pts hd.dealers.val ∧ D.base = pts (hd.dealers.val.take st.t.val) ∧
  (hd.missing.val ≠ [] → X.listed = pts hd.helpers.val) ∧ ∀ i : Fin 246, fv hd.coin.val[i.val]! = _root_.Seed.Setup.coin ω s D 0 i

/-- The row of a table as a row of the model. -/
def rowN (rw : table.Row) : RowN := r32 rw.u.val

/-- The row holds the model's entries: for the dealer at place k, its check value at 21 k and, outside the base, its
offset after all check values; for the missing party at place k and the helper at place l, offset and check value
in turn after all that the dealers hold. On the base the model's offset is zero. -/
def RowHolds (hd : table.Head) (rw : table.Row) (ω : (setupOf S st).Draws Key Key) (s : S)
    (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key) : Prop :=
  let m := padLen st.plan (rowN rw).val
  let nd := hd.dealers.length
  let own := 21 * nd + m * (nd - st.t.val)
  let l := fvs rw.values.val
  1 ≤ rw.u.val ∧ rw.u.val ≤ rowsOf st.plan ∧
  rw.values.length = own + (m + 21) * hd.missing.length * hd.helpers.length ∧ Reduced rw.values.val ∧
  (∀ k < nd, let e := _root_.Seed.Setup.entry ω s D X (rowN rw) (pt hd.dealers.val[k]!) 0
    (fun i => l.getD (21 * k + i.val) 0) = e.2 ∧
    padList e.1 = if k < st.t.val then List.replicate m 0 else (l.drop (21 * nd + m * (k - st.t.val))).take m) ∧
  ∀ k < hd.missing.length, ∀ i < hd.helpers.length,
    let a := own + (m + 21) * (k * hd.helpers.length + i)
    _root_.Seed.Setup.entry ω s D X (rowN rw) (pt hd.missing.val[k]!) (pt hd.helpers.val[i]!) =
      pairOf (m - 21) ((l.drop a).take (m + 21))

end World

/-! ## A vote's field -/

/-- The key in 32 bytes from place a. -/
def keyAt (b : List U8) (a : ℕ) : Key := fun i => Rust.byte (b.getD (a + i.val) 0#u8)
/-- The parties of 16 bytes from place a, rising, as setup::set_of reads them: party i + 1 for each set bit i. -/
def setOf (b : List U8) (a : ℕ) : List ℕ := (List.range 128).filterMap fun i =>
  if (b.getD (a + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none

/-- What a field names: for a dealer, its key at place 0; for a missing party, the f + 1 helpers that its first 16
bytes name, each with its key. None if the field is not so formed, names a party above n, or names a helper that is
not listed; so the places lie among the model's places of the party. -/
def decodeField (st : setup.Setup) (hd : table.Head) (j : U16) (b : List U8) : Option (Finset F × (F → Key)) :=
  if j ∈ hd.dealers.val then (if b.length = 32 then some ({0}, fun _ => keyAt b 0) else none)
  else if j ∈ hd.missing.val then
    let named := setOf b 0
    if b.length = 16 + 32 * (st.f.val + 1) ∧ (∀ x ∈ named, x ≤ st.n.val) ∧ named.length = st.f.val + 1 ∧
      ∀ x ∈ named, x ∈ Rust.nats hd.helpers.val
    then some ((named.map fun x => (x : F)).toFinset,
      fun h => keyAt b (16 + 32 * ((named.map fun x => (x : F)).idxOf h)))
    else none
  else none

/-- The point of P_v(j) that a field shows in the model, or none if it does not pass. -/
noncomputable def readField {S : Type} (st : setup.Setup) (hd : table.Head) (ω : (setupOf S st).Draws Key Key) (s : S)
    (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key) (v : RowN) (j : U16) (b : List U8) : Option (List F) := by
  classical
  exact (decodeField st hd j b).bind fun J =>
    if _root_.Seed.Setup.Passes ω s D X v (pt j) J.1 J.2 then
      some (padList (_root_.Seed.Setup.read ω s D X v (pt j) J.1 J.2)) else none

/-- The value that the fields of T rising voters open in the model, or none if one does not pass. -/
noncomputable def openFields {S : Type} (st : setup.Setup) (hd : table.Head) (ω : (setupOf S st).Draws Key Key) (s : S)
    (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key) (v : RowN) (voters : List U16) (fields : List (List U8)) :
    Option (List F) := by
  classical
  exact if voters.length = st.t.val ∧ fields.length = st.t.val ∧ voters.Pairwise (·.val < ·.val) ∧
      ∀ k < voters.length, (readField st hd ω s D X v voters[k]! fields[k]!).isSome then
    let dec (j : F) : Finset F × (F → Key) :=
      ((decodeField st hd (voters.getD (voters.findIdx (pt · = j)) 0#u16) (fields.getD (voters.findIdx (pt · = j)) [])).getD
        (∅, fun _ _ => 0))
    some (padList (_root_.Seed.Setup.opened ω s D X v (pts voters) (fun j => (dec j).1) (fun j => (dec j).2)))
  else none

/-- The keys with which a party votes in the model: its own, or for a missing party those of the first f + 1 listed
helpers, in rising order, whose derived key fits; with the bytes of the set of helpers first. -/
noncomputable def voteField {S : Type} (st : setup.Setup) (hd : table.Head) (ω : (setupOf S st).Draws Key Key) (s : S)
    (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key) (v : RowN) (j : U16) : Option (List ℕ) := by
  classical
  exact if j ∈ hd.dealers.val then some (List.ofFn fun i => (_root_.Seed.Setup.derived ω s X v (pt j) 0 i).val)
  else if j ∈ hd.missing.val then
    let fit := hd.helpers.val.filter fun h =>
      decide (_root_.Seed.Setup.Fits ω s D X v (pt j) (pt h) (_root_.Seed.Setup.derived ω s X v (pt j) (pt h)))
    if st.f.val + 1 ≤ fit.length then
      some (List.ofFn (fun i : Fin 16 => ((List.range 8).map fun b =>
          if ((fit.take (st.f.val + 1)).map (·.val)).contains (8 * i.val + b + 1) then 2 ^ b else 0).sum) ++
        ((fit.take (st.f.val + 1)).flatMap fun h =>
          List.ofFn fun i => (_root_.Seed.Setup.derived ω s X v (pt j) (pt h) i).val))
    else none
  else none

/-- The voter of party j holds the model's secrets of session s: its own secret at place 0, and for a missing party
the key of each listed helper's capsule, which is the forged helper's key in X or else the honest capsule's key. It was made
on a head of this session and run. -/
def VoterIs {S : Type} (st : setup.Setup) (hd : table.Head) (vt : table.Voter) (ω : (setupOf S st).Draws Key Key)
    (s : S) (X : (setupOf S st).Fix Key) : Prop :=
  key vt.secret.val = ω.secret (.own ((setupOf S st).party s (pt vt.j))) ∧
  (vt.j ∈ hd.missing.val → vt.keys.length = hd.helpers.length ∧ ∀ i < hd.helpers.length,
    (vt.keys.val.map fun z => key z.val).getD i 0 =
      match (if pt hd.helpers.val[i]! ∈ X.forged then X.capsule (pt vt.j) (pt hd.helpers.val[i]!) else none) with
      | some κ => κ
      | none => ω.secret (.capsule s (pt vt.j) (pt hd.helpers.val[i]!))) ∧
  st.sid = vt.sid ∧ hd.sid = vt.sid ∧ hd.run = vt.run

/-! ## Readings of any table -/

/-- A pure function of addresses (u, j, h, key) to the pad and mask values that the code's H(pad; ·) gives under run r. -/
def PadIs [varve.Ext] (pl : setup.Plan) (r : Array U8 48#usize) (pd : ℕ → ℕ → ℕ → Key → List F) : Prop :=
  ∀ (u : U32) (j h : U8) (κ : Array U8 32#usize) (n : Usize), n.val = padLen pl u.val + 21 →
    hash.pad r u j h κ n ⦃ e => e.length = n.val ∧ Reduced e.val ∧ fvs e.val = pd u.val j.val h.val (key κ) ⦄

/-- The code's check value of a pad and a mask under the coin g: mask plus the Hankel product of g with the pad. -/
def tagOf (g pad mask : List F) : List F :=
  List.ofFn fun i : Fin 21 => mask.getD i.val 0 + ∑ k : Fin pad.length, g.getD (i.val + k.val) 0 * pad[k]

/-- The point that a key gives at an address against an entry (offset, check value), as the code computes it from
any table: pad plus offset if mask plus the Hankel product is the check value. -/
def givesAny (pd : ℕ → ℕ → ℕ → Key → List F) (coin : List F) (m u j h : ℕ) (k : Key) (off e : List F) :
    Option (List F) :=
  let y := pd u j h k
  if tagOf coin (y.take m) (y.drop m) = e then some (List.zipWith (· + ·) (y.take m) (off ++ List.replicate m 0))
  else none

/-- The point of P_u(j) that a field shows against any row, as the code reads it. -/
def readAny (st : setup.Setup) (hd : table.Head) (pd : ℕ → ℕ → ℕ → Key → List F) (u : ℕ) (values : List F) (j : U16)
    (b : List U8) : Option (List F) :=
  let m := padLen st.plan u
  let nd := hd.dealers.length
  let own := 21 * nd + m * (nd - st.t.val)
  let coin := fvs hd.coin.val
  match hd.dealers.val.idxOf? j, hd.missing.val.idxOf? j with
  | some k, _ =>
    if b.length = 32 then
      givesAny pd coin m u j.val 0 (keyAt b 0)
        (if k < st.t.val then [] else (values.drop (21 * nd + m * (k - st.t.val))).take m)
        ((values.drop (21 * k)).take 21)
    else none
  | none, some k =>
    let named := setOf b 0
    if b.length = 16 + 32 * (st.f.val + 1) ∧ (∀ x ∈ named, x ≤ st.n.val) ∧ named.length = st.f.val + 1 then
      (named.mapIdx fun c x => (Rust.nats hd.helpers.val).idxOf? x |>.bind fun i =>
        let a := own + (m + 21) * (k * hd.helpers.length + i)
        givesAny pd coin m u j.val x (keyAt b (16 + 32 * c)) ((values.drop a).take m)
          ((values.drop (a + m)).take 21)).allSome.map fun ys =>
        List.ofFn fun i : Fin m => ∑ c : Fin ys.length,
          (lagrange (named.map fun x => (x : F)) 0).getD c.val 0 * ys[c].getD i.val 0
    else none
  | none, none => none

/-! ## The claims -/

/-- The session's setup is in range, as Setup::new makes it. -/
def SetupOk (st : setup.Setup) : Prop :=
  4 ≤ st.n.val ∧ st.n.val ≤ 128 ∧ st.f.val = (st.n.val - 1) / 3 ∧ st.t.val = st.n.val - st.f.val ∧ PlanOk st.plan

/-- A row has the length that its head gives, values below 3329 and a number in range. -/
def RowOk (st : setup.Setup) (hd : table.Head) (rw : table.Row) : Prop :=
  let m := padLen st.plan rw.u.val
  let nd := hd.dealers.length
  1 ≤ rw.u.val ∧ rw.u.val ≤ rowsOf st.plan ∧ Reduced rw.values.val ∧
  rw.values.length = 21 * nd + m * (nd - st.t.val) + (m + 21) * hd.missing.length * hd.helpers.length

/-- The head is of this setup, and the row holds the digest of the head. -/
def OfHead [varve.Ext] (st : setup.Setup) (hd : table.Head) (rw : table.Row) : Prop :=
  hd.sid = st.sid ∧ table.head_id hd = .ok rw.head

/-- Under a head of another name than the setup's, or with another digest than the row holds, the calls Row::check, Voter::field, Row::open and Row::open_seed give no value. -/
def Unbound [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64),
  (hd.sid ≠ st.sid ∨ ∃ d, table.head_id hd = .ok d ∧ d ≠ rw.head) →
  (∀ j b, table.Row.check rw st hd view j b = .ok none) ∧ (∀ vt, table.Voter.field vt st hd rw view = .ok none) ∧
  ∀ voters fields, table.Row.open rw st hd view voters fields = .ok none ∧ table.Row.open_seed rw st hd view voters fields = .ok none

/-- HashedHead::new keeps a head with its digest, and under such a pair check_hashed is check. Under another name or digest it gives nothing. -/
def Hashed [varve.Ext] : Prop :=
  (∀ hd d, table.head_id hd = .ok d → table.HashedHead.new hd = .ok ⟨hd, d⟩) ∧
  ∀ (st : setup.Setup) (h : table.HashedHead) (rw : table.Row) view j b,
    (table.head_id h.head = .ok h.id → table.Row.check_hashed rw st h view j b = table.Row.check rw st h.head view j b) ∧
    (h.head.sid ≠ st.sid ∨ h.id ≠ rw.head → table.Row.check_hashed rw st h view j b = .ok none)

/-- Any well-formed setup, head and row, with the row under this head and an H(pad; ·) that returns as PadIs says: a field's test never panics, on any bytes,
and gives what the row and the oracle say. -/
def ChecksAny [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64) (j : U16)
    (b : Slice U8)
    (pd : ℕ → ℕ → ℕ → Key → List F), SetupOk st → HeadOk st hd → RowOk st hd rw → OfHead st hd rw → PadIs st.plan hd.run pd →
  table.Row.check rw st hd view j b ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun y => fvs y.val) =
    if rowOfView st.plan view.val = some rw.u.val then readAny st hd pd rw.u.val (fvs rw.values.val) j b.val else none ⦄

/-- The table of the model: a field passes exactly when the view reads the row and the bytes decode to keys on which the model's Passes holds, and then gives the model's read. -/
def Reads [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64) (j : U16)
    (b : Slice U8)
    (S : Type) (run : S → Dig) (ω : (setupOf S st).Draws Key Key) (s : S) (D : (setupOf S st).Deal)
    (X : (setupOf S st).Fix Key), SetupOk st → Oracles st run hd.run ω s → HeadIs st hd ω s D X → RowHolds st hd rw ω s D X →
  OfHead st hd rw → table.Row.check rw st hd view j b ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun y => fvs y.val) =
    if rowOfView st.plan view.val = some rw.u.val then readField st hd ω s D X (rowN rw) j b.val else none ⦄

/-- The opening: T rising voters whose fields pass open the model's opened value, and anything else gives none. -/
def Opens [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64) (voters : Slice U16)
    (fields : Slice (alloc.vec.Vec U8)) (S : Type) (run : S → Dig) (ω : (setupOf S st).Draws Key Key) (s : S)
    (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key),
  SetupOk st → Oracles st run hd.run ω s → HeadIs st hd ω s D X → RowHolds st hd rw ω s D X → OfHead st hd rw →
  table.Row.open rw st hd view voters fields ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun y => fvs y.val) =
    if rowOfView st.plan view.val = some rw.u.val then openFields st hd ω s D X (rowN rw) voters.val (fields.val.map (·.val))
    else none ⦄

/-- The seed of a view: the model's H(seed; ·) on the head of the opened value. -/
def Seeds [varve.Ext] : Prop := ∀ (st : setup.Setup) (r : Array U8 48#usize) (view : U64) (value : Slice U16)
    (S : Type) (run : S → Dig) (ω : (setupOf S st).Draws Key Key) (s : S), Oracles st run r ω s → 21 ≤ value.length → Reduced value.val →
  table.seed r view value ⦃ y => key y = ω.seed s (v64 view.val) fun i => fv value.val[i.val]! ⦄

/-- A vote's field: the model's derived keys, those of the first f + 1 listed helpers that fit for a missing party. -/
def Votes [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64) (vt : table.Voter)
    (S : Type) (run : S → Dig) (ω : (setupOf S st).Draws Key Key) (s : S) (D : (setupOf S st).Deal)
    (X : (setupOf S st).Fix Key), SetupOk st → Oracles st run hd.run ω s → HeadIs st hd ω s D X →
  RowHolds st hd rw ω s D X → OfHead st hd rw → VoterIs st hd vt ω s X →
  table.Voter.field vt st hd rw view ⦃ r => r.map (fun y => Rust.nats y.val) =
    if rowOfView st.plan view.val = some rw.u.val then voteField st hd ω s D X (rowN rw) vt.j else none ⦄

/-- The seed of a view from T fields, with the opened value: the model's H(seed; ·) on the head of the opened value,
for a view that reads the row. -/
def OpenSeeds [varve.Ext] : Prop := ∀ (st : setup.Setup) (hd : table.Head) (rw : table.Row) (view : U64)
    (voters : Slice U16) (fields : Slice (alloc.vec.Vec U8)) (S : Type) (run : S → Dig) (ω : (setupOf S st).Draws Key Key)
    (s : S) (D : (setupOf S st).Deal) (X : (setupOf S st).Fix Key),
  SetupOk st → Oracles st run hd.run ω s → HeadIs st hd ω s D X → RowHolds st hd rw ω s D X → OfHead st hd rw →
  table.Row.open_seed rw st hd view voters fields ⦃ r => (∀ y ∈ r, Reduced y.2.val) ∧
    r.map (fun y => (key y.1, fvs y.2.val)) =
    if rowOfView st.plan view.val = some rw.u.val then
      (openFields st hd ω s D X (rowN rw) voters.val (fields.val.map (·.val))).map fun y =>
        (ω.seed s (v64 view.val) fun i => y.getD i.val 0, y)
    else none ⦄

end Refine.Seed
