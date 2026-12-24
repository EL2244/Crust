import Refine.Seed.Statement.Tree
import Refine.Seed.Statement.Log
import Seed.Statement.Session

/-!
# A member of the session refines the model's machine

The machine of Seed.Statement.Member has parameters: digests, a KEM, the check's matrices, orders, decoders, the layout
of columns and a process's coins. This file sets them from the code, reads a delivery as the machine's inbox, writes the
machine's post as bytes, and says when a member of the code holds a state of the machine. The claims say that new,
round and finish return on any delivery, that each round gives the bytes of the machine's post and keeps the relation,
which abort comes where the machine gives none, that an honest post reads back as the post that the machine made, that
the table's rows are read as the machine's table, and that the parameters meet the premises of the session's game. A
collision of H(post; ·) on a post whose part came, in a round that reads parts, ends the claims: that round returns, and nothing is said of
later calls.

One setup is one session, and row v of the model is row v + 1 of the table. The games take digests as the objects or as
answers of a random oracle on them, and signatures and the KEM as ideal. The step from hashes of bytes, ML-DSA and ML-KEM
to these is not in this file.
-/

noncomputable section
namespace Refine.Seed.Session

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical
open _root_.Seed (through hankel Kem)
open _root_.Seed.Session (Types Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing Pairs File Entries
  Shown Table dom members dealers missing nodes runOf)

/-! ## Outside calls -/

/-- A seed of 64 bytes. -/
abbrev Wide := Fin 64 → Fin 256
def wide (a : Array U8 64#usize) : Wide := fun i => Rust.byte a.val[i.val]!

/-- Pure functions for the hashes, ML-KEM and ML-DSA. A draw takes the seed, its owner, the context, the purpose and
the index. The last argument of a hash that gives values is their number. -/
structure Calls extends Log.Calls, Digests where
  (run counted listed : Dig → List ℕ → Dig)
  process : ℕ → Wide → Key → Dig → Key
  drawKey : Key → ℕ → Dig → ℕ → ℕ → Key
  drawWide : Key → ℕ → Dig → ℕ → ℕ → Wide
  drawValues : Key → ℕ → Dig → ℕ → ℕ → ℕ → List F
  key : Dig → ℕ → ℕ → ℕ → Key → Key
  pad : Dig → ℕ → ℕ → ℕ → Key → ℕ → List F
  stream : Dig → ℕ → ℕ → ℕ → Key → ℕ → List F
  weigh : Dig → ℕ → ℕ → List Dig → ℕ → List F
  (kemKey kemExpanded : Wide → List ℕ)
  kemValid : List ℕ → Bool
  encaps : List ℕ → Key → List ℕ × Key
  decaps : List ℕ → List ℕ → Key
  phasePair : Key → Option (ext.SigningKey × List ℕ)
  phaseKey : List ℕ → Option mldsa.verify.PublicKey

/-- The call returns n words that hold the values l. -/
def Gives (x : Result (alloc.vec.Vec U16)) (n : Usize) (l : List F) : Prop :=
  x ⦃ v => v.length = n.val ∧ Rust.nats v.val = residues l ⦄

/-- The code's calls return, with the values of H. A hash that gives values is asked for at most 2^32 of them. Its
body returns only if the output of cSHAKE256 holds as many values below 3329, which is not proved (Witness.Streams).
Encaps returns on a key that passed the input check, and Decaps on an expanded key and a ciphertext of 1,568 bytes. -/
def CallsAre [varve.Ext] (H : Calls) : Prop :=
  Log.CallsAre H.toCalls ∧ DigestsAre H.toDigests ∧
  (∀ c b, hash.run c b ⦃ d => dig d = H.run (dig c) (Rust.nats b.val) ⦄) ∧
  (∀ c b, hash.counted c b ⦃ d => dig d = H.counted (dig c) (Rust.nats b.val) ⦄) ∧
  (∀ c b, hash.listed c b ⦃ d => dig d = H.listed (dig c) (Rust.nats b.val) ⦄) ∧
  (∀ j x y c, hash.process j x y c ⦃ k => key k = H.process j.val (wide x) (key y) (dig c) ⦄) ∧
  (∀ s j c a i, hash.draw_key s j c a i ⦃ k => key k = H.drawKey (key s) j.val (dig c) a.val i.val ⦄) ∧
  (∀ s j c a i, hash.draw_wide s j c a i ⦃ k => wide k = H.drawWide (key s) j.val (dig c) a.val i.val ⦄) ∧
  (∀ s j c a i (n : Usize), n.val ≤ 2 ^ 32 →
    Gives (hash.draw_values s j c a i n) n (H.drawValues (key s) j.val (dig c) a.val i.val n.val)) ∧
  (∀ r u j h s, hash.key r u j h s ⦃ k => key k = H.key (dig r) u.val j.val h.val (key s) ⦄) ∧
  (∀ r u j h s (n : Usize), n.val ≤ 2 ^ 32 →
    Gives (hash.pad r u j h s n) n (H.pad (dig r) u.val j.val h.val (key s) n.val)) ∧
  (∀ r a i j s (n : Usize), n.val ≤ 2 ^ 32 →
    Gives (hash.stream r a i j s n) n (H.stream (dig r) a.val i.val j.val (key s) n.val)) ∧
  (∀ r a i d (n : Usize), n.val ≤ 2 ^ 32 →
    Gives (hash.weigh r a i d n) n (H.weigh (dig r) a.val i.val (d.val.map dig) n.val)) ∧
  (∀ s, ext.kem_key s ⦃ k => Rust.nats k.val = H.kemKey (wide s) ⦄) ∧
  (∀ s, ext.kem_expanded s ⦃ k => Rust.nats k.val.val = H.kemExpanded (wide s) ⦄) ∧
  (∀ k, ext.kem_key_valid k ⦃ y => y = H.kemValid (Rust.nats k.val) ⦄) ∧
  (∀ k m, H.kemValid (Rust.nats k.val) → ext.encapsulate k m ⦃ r =>
    r.map (fun y => (Rust.nats y.1.val, key y.2.val)) = some (H.encaps (Rust.nats k.val) (key m)) ⦄) ∧
  (∀ s (k c : Slice U8), Rust.nats k.val = H.kemExpanded s → c.length = 1568 → ext.decapsulate k c ⦃ r =>
    r.map (fun y => key y.val) = some (H.decaps (Rust.nats k.val) (Rust.nats c.val)) ⦄) ∧
  (∀ s, ext.phase_pair s ⦃ r => r.map (fun y => (y.1, Rust.nats y.2.val)) = H.phasePair (key s) ⦄) ∧
  ∀ k, ext.phase_key k ⦃ r => r = H.phaseKey (Rust.nats k.val) ⦄

/-- Lengths of ML-KEM-1024's and ML-DSA's outputs. The key of each seed passes the crate's test (the input check and the test for blank
keys), which FIPS 203 does not promise. The session's signature keys are expanded keys. -/
def Laws (H : Calls) : Prop :=
  (∀ s, (H.kemKey s).length = 1568 ∧ H.kemValid (H.kemKey s)) ∧ (∀ k m, H.kemValid k → (H.encaps k m).1.length = 1568) ∧
  (∀ s, ∀ y ∈ H.phasePair s, y.2.length = 2592) ∧ (∀ k c m r, ∀ y ∈ H.sign k c m r, y.length < 2 ^ 16) ∧
  (∀ s, ∀ y ∈ H.phasePair s, Log.SigningOk y.1) ∧ ∀ b, ∀ k ∈ H.phaseKey b, Log.PublicOk k

/-! ## The model's setup, and orders -/

variable (H : Calls) (st : setup.Setup)

/-- The rows of the table. -/
abbrev Rows := Fin (rowsOf st.plan - 1 + 1)
/-- The model's setup. A view that reads no row is given the first. -/
def model : _root_.Seed.Setup F Unit ViewN (Rows st) Party where
  row u := .ofNat _ ((rowOfView st.plan u.val).getD 1 - 1)
  committee _ := (Finset.range st.n.val).image fun i => ((i + 1 : ℕ) : F)
  party _ j := ⟨j.val % 256, Nat.mod_lt _ (by norm_num)⟩
  f _ := st.f.val
  T _ := st.t.val
  a := 21
  w := 21
  c := 246
  t v := padLen st.plan (v.val + 1) - 21
  mac v g := (hankel 21 g).comp (join _)

/-- The values that a dealer shares: all pads and masks, then a part of the coin. -/
def dealtLen : ℕ := pairsLen st.plan + 246
/-- The values that nd dealers' entries hold, and the number of columns into which they are cut. No set of points needs
more columns than Columns has. -/
def entriesLen (nd : ℕ) : ℕ := 21 * nd * rowsOf st.plan + padAt st.plan (rowsOf st.plan + 1) * (nd - st.t.val)
def width (nd : ℕ) : ℕ := columnsOf st.f.val (entriesLen st nd)
abbrev Columns := Fin (width st 3329)
/-- A run is its digest with its members. Keys and ciphertexts are bytes. The signature keys
of a join are those of the session and, if the plan has keyed views, of the next phase, in turn. -/
abbrev types : Types where
  G := Fin (dealtLen st + 35) → F; Col := Columns st; Sd := Wide; Cn := Key; EK := List ℕ; DK := List ℕ; Ct := List ℕ
  Vk := List ℕ; Key := Key; K := Key; Run := Dig × Finset F; PartD := Dig; Id := Dig; Counted := Dig; FileId := Dig
  Echoed := Dig; SliceD := Dig; Root := Dig; k := 36

/-- The points of a set, rising. -/
def rising (M : Finset F) : List F := ((List.range 3329).map (Nat.cast : ℕ → F)).filter (· ∈ M)
/-- The parties 1 to n. -/
def parties : List F := (List.range' 1 st.n.val).map (Nat.cast : ℕ → F)
/-- The parties at which x has a value, rising, with their values. -/
def present {α : Type} (l : List F) (x : F → Option α) : List (F × α) := l.filterMap fun j => (x j).map (j, ·)
/-- The f members that follow i in cyclic order. -/
def following (f : ℕ) (M : Finset F) (i : F) : List F :=
  (List.range f).map fun k => (rising M).getD (((rising M).idxOf i + k + 1) % (rising M).length) 0

/-! ## Layouts

A layout is a list of coordinates, each a linear map to F. The values of y are the coordinates applied to y in turn. -/

def vals {M : Type} [AddCommGroup M] [Module F M] (fs : List (M →ₗ[F] F)) (y : M) : List F := fs.map (· y)
def rows : List (Rows st) := List.finRange _
/-- The pad of a pair (head, then tail), and its mask or check value. -/
def padAxes (v : Rows st) : List ((model st).Pair v →ₗ[F] F) :=
  List.ofFn (fun i : Fin 21 => .proj i ∘ₗ .fst F _ _ ∘ₗ .fst F _ _) ++
    List.ofFn fun i : Fin ((model st).t v) => .proj i ∘ₗ .snd F _ _ ∘ₗ .fst F _ _
def maskAxes (v : Rows st) : List ((model st).Pair v →ₗ[F] F) := List.ofFn fun i : Fin 21 => .proj i ∘ₗ .snd F _ _
/-- The pads of all rows, then the masks. -/
def pairsAxes : List (Pairs (model st) →ₗ[F] F) :=
  (rows st).flatMap (fun v => (padAxes st v).map (· ∘ₗ .proj v)) ++
    (rows st).flatMap fun v => (maskAxes st v).map (· ∘ₗ .proj v)
/-- Pads and masks, then the coin. -/
def rowAxes : List ((model st).Row →ₗ[F] F) :=
  (pairsAxes st).map (· ∘ₗ .fst F _ _) ++ List.ofFn fun i : Fin 246 => .proj i ∘ₗ .snd F _ _
/-- Row by row: the check value of each dealer of M, then the offset of each but the first T. -/
def entryAxes (M : Finset F) : List (Entries (model st) →ₗ[F] F) := (rows st).flatMap fun v =>
  (rising M).flatMap (fun j => (maskAxes st v).map (· ∘ₗ .proj j ∘ₗ .proj v)) ++
    ((rising M).drop st.t.val).flatMap fun j => (padAxes st v).map (· ∘ₗ .proj j ∘ₗ .proj v)

variable {st}
def pairsList (y : Pairs (model st)) : List F := vals (pairsAxes st) y
def rowList (y : (model st).Row) : List F := vals (rowAxes st) y
def pointList (y : Point (model st) (types st)) : List F := rowList y.1 ++ List.ofFn (n := 36) y.2
/-- The shown check values: by party of M, then by row. -/
def shownList (M : Finset F) (y : Shown (model st)) : List F :=
  (rising M).flatMap fun j => (rows st).flatMap fun v => List.ofFn fun i : Fin 21 => y (v, j, i)
variable (st)
/-- The values that such lists hold. -/
def pairsOf (l : List F) : Pairs (model st) := fun v =>
  ((fun i => l.getD (padAt st.plan (v.val + 1) + i.val) 0, fun i => l.getD (padAt st.plan (v.val + 1) + 21 + i.val) 0),
    fun i => l.getD (maskAt st.plan (v.val + 1) + i.val) 0)
def rowOf (l : List F) : (model st).Row := (pairsOf st l, fun i => l.getD (pairsLen st.plan + i.val) 0)
def pointOf (l : List F) : Point (model st) (types st) := (rowOf st l, fun i => l.getD (dealtLen st + i.val) 0)
def shownFrom (M : Finset F) (l : List F) : Shown (model st) := fun y =>
  if y.2.1 ∈ M then l.getD (21 * ((rising M).idxOf y.2.1 * rowsOf st.plan + y.1.val) + y.2.2.val) 0 else 0
def entriesOf (M : Finset F) (l : ℕ → F) : Entries (model st) := fun v j =>
  let a := 21 * M.card * v.val + padAt st.plan (v.val + 1) * (M.card - st.t.val)
  let k := (rising M).idxOf j
  let b := a + 21 * M.card + padLen st.plan (v.val + 1) * (k - st.t.val)
  if j ∈ M then (if k < st.t.val then 0 else (fun i => l (b + i.val), fun i => l (b + 21 + i.val)),
    fun i => l (a + 21 * k + i.val)) else 0

/-! ## Bytes -/

def packF (l : List F) : List ℕ := pack12 (residues l)
def unpackF (b : List ℕ) (n : ℕ) : Option (List F) := (unpack12 b n).map (·.map (Nat.cast : ℕ → F))
def keyBytes (k : Key) : List ℕ := List.ofFn fun i => (k i).val
def keyIn (b : List ℕ) (a : ℕ) : Key := fun i => .ofNat 256 (b.getD (a + i.val) 0)
def digIn (b : List ℕ) (a : ℕ) : Dig := fun i => .ofNat 256 (b.getD (a + i.val) 0)
def setOfPoints (M : Finset F) : List ℕ := setBytes ((rising M).map ZMod.val)
variable {st}
def restBytes (r : Option (Point (model st) (types st))) : List ℕ := (r.map fun y => packF (pointList y)).getD []
/-- A part: the ciphertext, then the rest. Bytes of another length than a ciphertext's stand for a whole part that is
malformed. -/
def partBytes : Option (Part (model st) (types st)) → List ℕ
  | none => []
  | some (c, r) => if c.length = 1568 then c ++ restBytes r else c
/-- The response of dealer i among the members M, at 0 and then at the members that follow i. -/
def responses (M : Finset F) (i : F) (d : Dealing (F := F) (types st)) : List (List F) :=
  (0 :: following st.f.val M i).map fun x => List.ofFn (n := 36) (d.2 x)
def fileBytes (x : File (model st) (types st)) : List ℕ :=
  (present (parties st) x).flatMap fun y => y.2.1 ++ packF (pairsList y.2.2)
def sliceBytes (nd : ℕ) (z : Option (Columns st → F)) : List ℕ :=
  (z.map fun y => packF ((List.ofFn y).take (width st nd))).getD []
/-- The ciphertexts of a table, by missing party and then by helper, its head, and its row v. -/
def others (t : Table (model st) (Dig × Finset F) (List ℕ)) : Finset F := (model st).committee () \ t.dealers
def capsuleBytes (t : Table (model st) (Dig × Finset F) (List ℕ)) : List ℕ :=
  (rising (others t)).flatMap fun j => (rising t.listed).flatMap fun h => (t.capsule j h).getD []
def headBytes (t : Table (model st) (Dig × Finset F) (List ℕ)) : List ℕ :=
  Rust.nats st.sid.val ++ Log.bytesOf t.run.1 ++ setOfPoints t.dealers ++ setOfPoints t.listed ++
    packF (List.ofFn (n := 246) t.coin) ++ Log.bytesOf (H.capsules (capsuleBytes t))
def leafList (t : Table (model st) (Dig × Finset F) (List ℕ)) (v : Rows st) : List F :=
  (rising t.dealers).flatMap (fun j => vals (maskAxes st v) (t.entry v j 0)) ++
    ((rising t.dealers).drop st.t.val).flatMap (fun j => vals (padAxes st v) (t.entry v j 0)) ++
    (rising (others t)).flatMap fun j => (rising t.listed).flatMap fun h =>
      vals (padAxes st v ++ maskAxes st v) (t.entry v j h)
def leaves (t : Table (model st) (Dig × Finset F) (List ℕ)) : List Dig :=
  (rows st).map fun v => H.leaf t.run.1 (v.val + 1) (packF (leafList t v))
variable (st)

/-! ## The machine's parameters -/

/-- The code's decoder at degree f on 2f + 1 senders: the values at each point, as a list of len values. -/
def decode (len : ℕ) (posts : F → Option (List F)) : Option (F → List F) :=
  let l := present (rising Finset.univ) posts
  (agreed st.f.val (2 * st.f.val + 1) (l.map (·.1)) (l.map (·.2)) len).map fun act =>
    valueAt st.f.val (l.map (·.1)) (l.map (·.2)) act len
/-- The check: the Hankel matrix of the weights, with 36 rows, on the dealt values. -/
def check (g : Fin (dealtLen st + 35) → F) : (model st).Row →ₗ[F] (Fin 36 → F) :=
  hankel 36 g ∘ₗ .pi fun i : Fin (dealtLen st) => (rowAxes st).getD i.val 0
def low (n : ℕ) (M : Finset F) : Finset F := ((rising M).take n).toFinset
def decCoin (posts : F → Option (Fin 246 → F)) : Option (F → Fin 246 → F) :=
  (decode st 246 fun h => (posts h).map List.ofFn).map fun W x i => (W x).getD i.val 0
/-- A post counts only if it is zero outside the parties of M, or outside the columns in use. -/
def decShown (M : Finset F) (posts : F → Option (Shown (model st))) : Option (F → Shown (model st)) :=
  (decode st (21 * rowsOf st.plan * M.card) fun h =>
    ((posts h).filter fun y => ∀ i, i.2.1 ∉ M → y i = 0).map (shownList M)).map fun W x => shownFrom st M (W x)
def decCol (M : Finset F) (posts : F → Option (Columns st → F)) : Option (F → Columns st → F) :=
  (decode st (width st M.card) fun h => ((posts h).filter fun y => ∀ c, width st M.card ≤ c.val → y c = 0).map fun y =>
    (List.ofFn y).take (width st M.card)).map fun W x c => (W x).getD c.val 0
/-- The entries cut into f + 1 rows of one width and filled with zeros, and back. -/
def flat (M : Finset F) : Entries (model st) →ₗ[F] (Fin (st.f.val + 1) → Columns st → F) := .pi fun l => .pi fun c =>
  if c.val < width st M.card then (entryAxes st M).getD (l.val * width st M.card + c.val) 0 else 0
def unflat (M : Finset F) (W : Fin (st.f.val + 1) → Columns st → F) : Entries (model st) :=
  entriesOf st M fun a => (List.ofFn (W (.ofNat _ (a / width st M.card)))).getD (a % width st M.card) 0

/-- The plan of a run with nd dealers. Only the digest of a slice reads nd, since a slice is packed at its width. -/
def plan (nd : ℕ) : Plan (model st) (types st) where
  run s x := (H.run (dig st.sid) ((present (parties st) x).flatMap fun y => y.1.val :: (y.2.1 ++ y.2.2)),
    dom (p := model st) s x)
  part y := H.part (partBytes y)
  id r i d := H.post r.1 i.val ([2, st.n.val] ++ (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) ++
    packF (responses r.2 i d).flatten)
  counted r x := H.counted r.1 ((present (parties st) x).flatMap fun y => y.1.val :: Log.bytesOf y.2)
  fileId c h x := H.post c h.val ([5, 0] ++ fileBytes x)
  echoed c x := if present (parties st) x = [] then c else H.listed c
    ((present (parties st) x).flatMap (fun y => Log.bytesOf y.2) ++ setBytes ((present (parties st) x).map (·.1.val)))
  slice z := H.part (sliceBytes nd z)
  root t := H.root (headBytes H t) (nodeAt H.node (leaves H t) 1)
  kem := ⟨fun s => (H.kemKey s, H.kemExpanded s), H.encaps, H.decaps⟩
  longKey a := ((st.encapsulation.val.map fun k => Rust.nats k.val).getD (a.val - 1) [])
  check := check st
  streamed _ M i := (following st.f.val M i).toFinset
  low := low
  decCoin _ := decCoin st
  decShown _ := decShown st
  decCol _ := decCol st
  flat _ := flat st
  unflat _ := unflat st

/-- One process: its party, the secret of the party's short keys, and the seed of the process. -/
structure Process where
  me : ℕ
  (own seed : Key)

variable (π : Process)
/-- The seed of the next phase, and that of the coins of signatures. -/
def phaseSeed : Key := H.drawKey π.seed π.me (dig st.sid) 7 0
def hedgeSeed : Key := H.drawKey π.seed π.me (dig st.sid) 3 0
/-- The signing key of the session with the signature keys of the join, or none if ML-DSA's key generation fails. -/
def phaseKeys : Option (ext.SigningKey × List ℕ) :=
  (H.phasePair (H.drawKey π.seed π.me (dig st.sid) 6 0)).bind fun a => if st.plan.count.val = 0 then some a else
    (H.phasePair (H.drawKey (phaseSeed H st π) π.me (dig st.sid) 6 0)).map fun b => (a.1, a.2 ++ b.2)
/-- What the process reads. Its draws after the join, except those for signatures, are made under the run's digest. -/
def env : Env (model st) (types st) where
  s := ()
  me := π.me
  own := π.own
  seed := H.drawWide π.seed π.me (dig st.sid) 0 0
  vk := ((phaseKeys H st π).map (·.2)).getD []
  dealCoins r j := H.drawKey π.seed π.me r.1 1 j.val
  fileCoins r j := H.drawKey π.seed π.me r.1 5 j.val
  part r i := (H.drawValues π.seed π.me r.1 4 0 246).getD i.val 0
  blind r i := (H.drawValues π.seed π.me r.1 2 0 36).getD i.val 0
  key r v j h := H.key r.1 (v.val + 1) j.val h.val
  pad r v j h k := pairOf _ (H.pad r.1 (v.val + 1) j.val h.val k (padLen st.plan (v.val + 1) + 21))
  stream r i j k := pointOf st (H.stream r.1 0 i.val j.val k (dealtLen st + 36))
  weigh r i d c := (H.weigh r.1 0 i.val ((parties st).map d) (dealtLen st + 35)).getD c.val 0

/-! ## A delivery as an inbox -/

/-- The rest of a part: nothing, or a packed point. None if it is neither. -/
def restOf (b : List ℕ) : Option (Option (Point (model st) (types st))) :=
  if b = [] then some none else (unpackF b (dealtLen st + 36)).map (some <| pointOf st ·)
/-- A part that came. Malformed bytes get the shape that fails the check. -/
def partOf (streamed : Prop) (b : List ℕ) : Part (model st) (types st) :=
  match (if 1568 ≤ b.length then restOf st (b.drop 1568) else none) with
  | some r => (b.take 1568, r)
  | none => (b, if streamed then some 0 else none)
/-- The first answer to j from place a on: the coins and the rest of the part. None if a length overruns before it. -/
def answerTo (b : List ℕ) (j a : ℕ) : Option (Key × List ℕ) :=
  if a + 37 ≤ b.length ∧ a + 37 + Log.lengthAt b (a + 33) ≤ b.length then
    if b.getD a 0 = j then some (keyIn b (a + 1), (b.drop (a + 37)).take (Log.lengthAt b (a + 33)))
    else answerTo b j (a + 37 + Log.lengthAt b (a + 33))
  else none
termination_by b.length - a
decreasing_by omega
/-- The digests of the parts, by party. -/
def digestsOf (l : List Dig) (j : F) : Dig := if j ∈ parties st then l.getD (j.val - 1) (H.part []) else H.part []
def columns (l : List F) (c : Columns st) : F := l.getD c.val 0

variable (m : Member (model st) (types st))
/-- Party i's post of the step that m made last, as the machine reads it. None only if the code passes over it. A body of
the step spread that holds no shown values reads as ones, which decShown leaves out, and its slice still counts. -/
def bodyOf (i : F) (x : Log.Message) :
    Option (Body (model st) (types st) × Option (Part (model st) (types st)) × Option (Columns st → F)) :=
  let e := env H st π
  let M := members e m
  let b := x.body
  match m.last with
  | none => none
  | some .join => if b.length = 1568 + (if st.plan.count.val = 0 then 2592 else 5184) ∧ H.kemValid (b.take 1568) then
      some (.join (b.take 1568) (b.drop 1568), none, none) else none
  | some .deal => if x.parts.length = st.n.val then (unpackF b ((st.f.val + 1) * 36)).map fun l =>
      let xs := 0 :: following st.f.val M i
      (.deal (digestsOf H st x.parts, fun y c => if y ∈ xs then l.getD (36 * xs.idxOf y + c.val) 0 else 0),
        x.part.map (partOf st ((π.me : F) ∈ xs)), none) else none
  | some .state => some (.state fun j =>
      let a := 49 * (rising M).idxOf j
      if b.length = 49 * M.card ∧ j ∈ M ∧ (b.getD a 0 = 1 ∨ b.getD a 0 = 2) then
        some (decide (b.getD a 0 = 1), digIn b (a + 1)) else none, none, none)
  | some .answer =>
      some (.answer fun j => (answerTo b j.val 0).bind fun y => (restOf st y.2).map (y.1, ·), none, none)
  | some .file =>
      let each := 1568 + packedLen (pairsLen st.plan)
      let values k := unpackF ((b.drop (each * k + 1568)).take (each - 1568)) (pairsLen st.plan)
      if x.parts = [] ∧ b = [] then some (.file fun _ => none, none, none)
      else if x.parts = [] ∧ b.length = each * (missing e m).card ∧ ∀ k < (missing e m).card, (values k).isSome then
        some (.file fun j => if j ∈ missing e m then
          let k := (rising (missing e m)).idxOf j
          some ((b.drop (each * k)).take 1568, pairsOf st ((values k).getD [])) else none, none, none)
      else none
  | some .echo => if x.parts = [] ∧ b = [] then some (.echo, none, none) else none
  | some .coin => some (.coin ((unpackF b 246).map fun l c => l.getD c.val 0), none, none)
  | some .spread => if x.parts = [] ∧ b = [] then some (.spread none, none, none) else
      some (.spread (some (digestsOf H st x.parts,
          ((unpackF b (21 * rowsOf st.plan * (missing e m).card)).map (shownFrom st (missing e m))).getD 1)),
        none, (x.part.bind (unpackF · (width st (dealers e m).card))).map (columns st))
  | some .gather => some (.gather ((unpackF b (width st (dealers e m).card)).map (columns st)), none, none)
  | some .show => some (.show (digIn b 0), none, none)
def inboxOf (x : F → Option Log.Message) : Inbox (model st) (types st) := fun i => (x i).bind (bodyOf H st π m i)
/-- The plan under which m runs. -/
def planOf : Plan (model st) (types st) := plan H st (dealers (env H st π) m).card
/-- One round of the machine on these posts. -/
def next (x : F → Option Log.Message) : _root_.Seed.Session.Out (model st) (types st) :=
  _root_.Seed.Session.round (planOf H st π m) (env H st π) m (inboxOf H st π m x)
/-- The states that the machine reaches on any posts. -/
inductive Reached : Member (model st) (types st) → Prop
  | start : Reached {}
  | step {m m' y} (x) : Reached m → next H st π m x = some (m', y) → Reached m'

/-! ## A post as bytes -/

def number : Option Step → ℕ
  | none => 0 | some .join => 1 | some .deal => 2 | some .state => 3 | some .answer => 4 | some .file => 5
  | some .echo => 6 | some .coin => 7 | some .spread => 8 | some .gather => 9 | some .show => 10
def contextOf : Ctx (S := Unit) (types st) → Dig
  | .sid _ => dig st.sid | .run r => r.1 | .counted c => c | .echoed c => c
/-- The body that the member posts as it reaches the state m. A statement that says nothing on a dealer holds 48
zeros in place of the post's digest. -/
def bodyBytes : Body (model st) (types st) → List ℕ
  | .join ek vk => ek ++ vk
  | .deal d => packF (responses (members (env H st π) m) π.me d).flatten
  | .state x => (rising (members (env H st π) m)).flatMap fun i => match x i with
    | some (b, id) => (if b then 1 else 2) :: Log.bytesOf id
    | none => 0 :: List.replicate 48 0
  | .answer x => (present (parties st) x).flatMap fun y => y.1.val :: (keyBytes y.2.1 ++ Log.frame (restBytes y.2.2))
  | .file x => fileBytes x
  | .echo => []
  | .coin x => (x.map fun y => packF (List.ofFn (n := 246) y)).getD []
  | .spread x => (x.map fun y => packF (shownList (missing (env H st π) m) y.2)).getD []
  | .gather x => sliceBytes (dealers (env H st π) m).card x
  | .show x => Log.bytesOf x
/-- One part for each party in a dealing and in a spread of slices, and else none. -/
def partsBytes (y : Post (model st) (types st)) : List (List ℕ) := match y.2.1 with
  | .deal _ => (parties st).map fun j => partBytes (y.2.2.1 j)
  | .spread (some _) => (parties st).map fun j => sliceBytes (dealers (env H st π) m).card (y.2.2.2 j)
  | _ => []
/-- The reply, signed with the lasting key at the join and on the root and else with the session's, or none if signing
fails. -/
def reply (lasting session : ext.SigningKey) (y : Post (model st) (types st)) : Option (List ℕ) :=
  Log.written H.toCalls (if number m.last = 1 ∨ number m.last = 10 then lasting else session) π.me (contextOf st y.1)
    (number m.last) (bodyBytes H st π m y.2.1) (partsBytes H st π m y)
    (H.drawKey (hedgeSeed H st π) π.me (dig st.sid) 9 (number m.last))

/-! ## A member of the code holds a state of the machine -/

def words (v : alloc.vec.Vec U16) : List ℕ := Rust.nats v.val
def octets (v : alloc.vec.Vec U8) : List ℕ := Rust.nats v.val
def numbers (M : Finset F) : List ℕ := (rising M).map ZMod.val
def stepNumber : Option session.Step → ℕ
  | none => 0 | some .Join => 1 | some .Deal => 2 | some .State => 3 | some .Answer => 4 | some .File => 5
  | some .Echo => 6 | some .Coin => 7 | some .Spread => 8 | some .Gather => 9 | some .Show => 10
/-- A source as its seed, owner and context. An erased source is zero. -/
def sourceOf (s : source.Source) : Key × ℕ × Dig := (key s.seed.val, s.owner.val, dig s.context)
def headOf (h : table.Head) : Dig × Dig × List ℕ × List ℕ × List ℕ × List ℕ × Dig :=
  (dig h.sid, dig h.run, words h.dealers, words h.missing, words h.helpers, words h.coin, dig h.capsules)
/-- The ring holds each member's signature key at place a of its keys, if that key expands. -/
def RingIs (k : setup.Keyring) (a : ℕ) : Prop :=
  let l := present (rising (members (env H st π) m)) fun j => (m.joins j).bind fun x => H.phaseKey ((x.2.drop a).take 2592)
  words k.parties = l.map (·.1.val) ∧ k.keys.val = l.map (·.2)
variable {st} in
/-- The code's table holds the machine's: head, ciphertexts, rows with the digest of the head, and tree. -/
def TableIs (t : Table (model st) (Dig × Finset F) (List ℕ)) (r : table.Table) : Prop :=
  headOf r.head = (dig st.sid, t.run.1, numbers t.dealers, numbers (others t), numbers t.listed,
    residues (List.ofFn (n := 246) t.coin), H.capsules (capsuleBytes t)) ∧
  (octets r.capsules = capsuleBytes t ∧ ∀ x ∈ r.rows.val, dig x.head = H.root (Refine.Seed.headBytes r.head) 0) ∧
  r.rows.val.map (fun x => (x.u.val, words x.values)) = (rows st).map (fun v => (v.val + 1, residues (leafList t v))) ∧
  r.tree.val.map dig = nodesOf H.node (leaves H t)
/-- The join list: each member's number and join, in turn. -/
def roster : List ℕ := (present (parties st) m.joins).flatMap fun y => y.1.val :: (y.2.1 ++ y.2.2)
/-- What the next phase takes: the name, the run, its seed, the first batch, the parties that did not join if the log is timely,
the members' second keys, and from the step coin on the points of the tails, if the member holds a point of each counted dealer. -/
def CarryIs (c : session.Carry) : Prop :=
  let q := planOf H st π m
  let e := env H st π
  (c.sid = st.sid ∧ dig c.run = (runOf q e m).1) ∧ sourceOf c.seed = (phaseSeed H st π, π.me, dig st.sid) ∧ c.batch.val = 1 ∧
  words c.faulty = (if st.plan.timely then numbers ((model st).committee () \ members e m) else []) ∧
  RingIs H st π m c.keys 2592 ∧ words c.tails.val = if 7 ≤ number m.last then
    ((_root_.Seed.Session.carry q e m).map fun y => residues ((rows st).flatMap fun v => List.ofFn (y v))).getD [] else []

open _root_.Seed.Session (context dealing parts sharing share Whole tableOf) in
/-- Field by field, with n the number of the last step. The code drops the dealing and the held posts when the dealers
are fixed (and the points too then if it lacks one of a counted dealer), the points and the process's seed at step 8, and the session's signing key at step 9.
The seed of the signatures' coins and the carry stay. -/
def Holds (r : session.Member) : Prop :=
  let q := planOf H st π m
  let e := env H st π
  let n := number m.last
  let run := runOf q e m
  let listed := dom (p := model st) () m.files
  let t := tableOf q e m 0 0
  r.me.val = π.me ∧ stepNumber r.last = n ∧ dig r.context = contextOf st (context q e m) ∧
  sourceOf r.seed = (if n ≤ 7 then (π.seed, π.me, dig st.sid) else 0) ∧
  sourceOf r.bound = (if 2 ≤ n ∧ n ≤ 7 then (π.seed, π.me, run.1) else 0) ∧
  (sourceOf r.hedge = (hedgeSeed H st π, π.me, dig st.sid) ∧ r.sid = st.sid ∧ octets r.roster = roster st m) ∧
  octets r.join = (if 1 ≤ n then H.kemKey e.seed ++ e.vk else []) ∧
  r.signer = (if 1 ≤ n ∧ n ≤ 8 then (phaseKeys H st π).map (·.1) else none) ∧ RingIs H st π m r.keys 0 ∧
  r.frame.map (fun x => (dig x.run, x.n, words x.members, x.keys.val.map octets,
      x.sharings.val.map fun s => (s.degree, s.len.val, s.zero))) =
    (if 2 ≤ n then some (run.1, st.n, numbers (members e m), (present (rising (members e m)) m.joins).map (·.2.1),
      [(st.f, dealtLen st, false)]) else none) ∧
  r.dealt.map (fun x => (octets x.body, x.parts.val.map octets, x.own.val.map (words ·.val))) =
    (if 2 ≤ n ∧ n ≤ 4 then some (packF (responses (members e m) π.me (dealing q e m)).flatten,
      (parties st).map fun j => partBytes (parts q e m j),
      if n = 2 then [residues (rowList (sharing q e m π.me).1)] else []) else none) ∧
  r.held.val.map (fun x => (x.dealer.val, dig x.id, x.parts.val.map dig, x.sums.val.map words,
      x.shares.map (·.val.map (words ·.val)), x.passed.val, words x.complaints)) =
    (if n = 3 ∨ n = 4 then (present (rising (members e m)) m.held).map fun y =>
      (y.1.val, q.id run y.1 y.2.1, (parties st).map y.2.1.1, (responses (members e m) y.1 y.2.1).map residues,
        y.2.2.map fun x => [residues (rowList x)], (m.tally y.1).1, numbers (m.tally y.1).2) else []) ∧
  r.shares.val.map words = (if 5 ≤ n ∧ n ≤ 7 ∧ Whole e m then
    (rising (dealers e m)).map fun i => residues (rowList ((share m i).getD 0)) else []) ∧
  r.head.map headOf = (if 5 ≤ n ∧ n ≤ 9 then some (dig st.sid, run.1, numbers (dealers e m), numbers (missing e m),
    numbers listed, (m.coin.map fun g => residues (List.ofFn (n := 246) g)).getD [], H.capsules (capsuleBytes t))
    else none) ∧
  octets r.capsules = (if n ≤ 9 then capsuleBytes t else []) ∧
  r.files.val.map words = (if n ≤ 9 then (rising (missing e m)).flatMap fun j => (rising listed).map fun h =>
    residues (pairsList ((((m.files h).bind (· j)).map (·.2)).getD 0)) else []) ∧
  r.shown.val.map words = (if n = 9 then
    (rising listed).map fun h => residues (shownList (missing e m) (m.shown h)) else []) ∧
  (if 2 ≤ n ∧ st.plan.count.val ≠ 0 then ∃ c ∈ r.carry, CarryIs H st π m c else r.carry = none) ∧
  match m.table with
  | some t => ∃ x ∈ r.table, TableIs H t x
  | none => r.table = none

/-- Words have 64 bits, the setup is as Setup::new makes it, the process belongs to one of its parties, and the party's
lasting key is an expanded key. -/
def Ready (id : setup.Identity) : Prop :=
  2 ^ 63 ≤ Usize.max ∧ SetupOk st ∧ Log.KeysOk st.keys ∧ st.encapsulation.length = st.n.val ∧
  (∀ k ∈ st.encapsulation.val, H.kemValid (octets k)) ∧ 1 ≤ π.me ∧ π.me ≤ st.n.val ∧ π.own = key id.own ∧
  Log.SigningOk id.signing

/-- The posts of a delivery under the context and the step of the last post, signed with the lasting keys after the join
and else with those of the run. None if the framing breaks. The first round reads nothing. -/
def delivered (r : session.Member) (b : List ℕ) : Option (F → Option Log.Message) :=
  if number m.last = 0 then some fun _ => none else
    (Log.posts H.toCalls st.n.val (if number m.last = 1 then st.keys else r.keys) (dig r.context) (number m.last) π.me
      b).map (Log.inbox b)
/-- The abort where the machine gives none: Order after the last step and if T joins came without this process's own,
and else TooFew. -/
def refusal (x : F → Option Log.Message) : Abort :=
  if number m.last = 10 ∨ number m.last = 1 ∧ st.t.val ≤ (dom (p := model st) () (inboxOf H st π m x)).card then .Order
  else .TooFew
/-- The proof holds T signatures of 3,309 bytes, each after its signer, with rising signers, on this step and root. -/
def Proves (step : ℕ) (root : Dig) (b : List ℕ) : Prop :=
  b.length = st.t.val * 3310 ∧ (0 :: (List.range st.t.val).map fun k => b.getD (3310 * k) 0).IsChain (· < ·) ∧
  ∀ k < st.t.val, Log.signedBy H.toCalls st.keys (b.getD (3310 * k) 0) Log.context
    (Log.bytesOf (Log.idOf H.toCalls (dig st.sid) (b.getD (3310 * k) 0) step (Log.bytesOf root) []))
    ((b.drop (3310 * k + 1)).take 3309)

/-! ## The claims on the code -/

/-- A new member holds the machine's first state, under the seed that H(process; ·) gives. -/
def New [varve.Ext] : Prop := ∀ H st (id : setup.Identity) (me : U16) fresh, CallsAre H → me.val ≤ 128 →
  session.Member.new st id me fresh ⦃ r =>
    Holds H st ⟨me.val, key id.own, H.process me.val (wide id.secret) (key fresh) (dig st.sid)⟩ {} r ⦄

/-- At a step that reads parts, a post whose part came shares its digest under H(post; ·) with another head of its
sender in the delivery b: a collision. -/
def Clashes (r : session.Member) (b : List ℕ) : Prop := (number m.last = 2 ∨ number m.last = 8) ∧
  ∃ x ∈ delivered H st π m r b, ∃ j, ∃ y ∈ x j, y.part.isSome ∧ Log.Clash H.toCalls (dig r.context) j.val b y.id

/-- The inner call step of a round (see Setup.Places), on any delivery. It returns, and unless the delivery clashes the following holds. Broken framing gives
Malformed and changes nothing. Where the machine gives none, the code aborts and changes nothing, but that too few
counted dealers end the dealing and the held posts. Else the member holds the machine's next state, and gives the bytes
of its post, or Signing if ML-DSA gives no signature. -/
def Round [varve.Ext] : Prop := ∀ H st π id m r (b : Slice U8) signer vk, CallsAre H → Laws H → Ready H st π id →
  phaseKeys H st π = some (signer, vk) → Reached H st π m → Holds H st π m r →
  session.Member.step r st id b ⦃ o => Clashes H st π m r (Rust.nats b.val) ∨
    match delivered H st π m r (Rust.nats b.val) with
    | none => o = (.Err .Malformed, r)
    | some x => match next H st π m x with
      | none => o = (.Err (refusal H st π m x), if number m.last = 3 ∨ number m.last = 4 then
          { r with dealt := none, held := alloc.vec.Vec.new _ } else r)
      | some (m', y) => Holds H st π m' o.2 ∧
          Log.outcome octets o.1 = (reply H st π m' id.signing signer y).elim (.inr .Signing) .inl ⦄

/-- A process whose signature keys cannot be made does not join, and one of no party gets no further than its join. -/
def Stops [varve.Ext] : Prop := ∀ H st π id r (b : Slice U8), CallsAre H → Laws H →
  (Ready H st π id → phaseKeys H st π = none → Holds H st π {} r →
    session.Member.step r st id b ⦃ o => o.1 = .Err .TooFew ∧ o.2.last = none ⦄) ∧
  (r.last ≠ none → r.me.val = 0 ∨ st.n.val < r.me.val → session.Member.step r st id b ⦃ o => o = (.Err .Order, r) ⦄)

/-- The end, on any delivery. With T posts that name no part, have a signature of 3,309 bytes and show the root of the
machine's table, the member gives up the table and the carry, with the first T signatures, and these prove the root.
Each abort changes nothing. -/
def Finish [varve.Ext] : Prop := ∀ H st π id m r (b : Slice U8), CallsAre H → Ready H st π id →
  Reached H st π m → Holds H st π m r →
  session.Member.finish r st b ⦃ o => match m.table with
    | none => o = (.Err .Order, r)
    | some t => match Log.posts H.toCalls st.n.val st.keys (dig st.sid) 10 π.me (Rust.nats b.val) with
      | none => o = (.Err .Malformed, r)
      | some ps =>
        let root := (planOf H st π m).root t
        let good := ps.filter fun p =>
          p.parts = [] ∧ p.sig.2 - p.sig.1 = 3309 ∧ Log.within (Rust.nats b.val) p.body = Log.bytesOf root
        if good.length < st.t.val then o = (.Err .TooFew, r) else
          ∃ d, o = (.Ok d, { r with table := none, carry := none }) ∧ some d.table = r.table ∧ d.carry = r.carry ∧
            octets d.proof = ((good.take st.t.val).flatMap fun p => p.sender :: Log.within (Rust.nats b.val) p.sig) ∧
            Proves H st 10 root (octets d.proof) ⦄

/-- The test of a proof, on any bytes, and what a member says of itself. -/
def Tells [varve.Ext] : Prop := ∀ H st, CallsAre H → SetupOk st → Log.KeysOk st.keys →
  (∀ step root b, session.proved st step root b ⦃ y => y = true ↔ Proves H st step.val (dig root) (Rust.nats b.val) ⦄) ∧
  (∀ root b, session.certified st root b ⦃ y => y = true ↔ Proves H st 10 (dig root) (Rust.nats b.val) ⦄) ∧
  (∀ r, session.Member.posted r ⦃ y => y = (r.last, r.context) ⦄ ∧
    session.Member.take_carry r ⦃ y => y = (r.carry, { r with carry := none }) ⦄) ∧
  ∀ π m r, 1 ≤ π.me → (phaseKeys H st π).isSome → Reached H st π m → Holds H st π m r →
    session.Member.erased r ⦃ y => y = true ↔ 9 ≤ number m.last ⦄

variable {st} in
/-- The point that a field shows against the machine's table, or none if it does not pass. -/
def shows (t : Table (model st) (Dig × Finset F) (List ℕ)) (hd : table.Head) (v : Rows st) (j : U16) (b : List U8) :
    Option (List F) := (decodeField st hd j b).bind fun J =>
  if Table.Passes (τ := types st) t (env H st π).pad v (pt j) J.1 J.2 then
    some (padList (Table.read (τ := types st) t (env H st π).pad v (pt j) J.1 J.2)) else none

/-- The table that a member ends with is well formed, and its rows test and open fields as the machine's table does:
these are the functions of the game's events OtherValue and NoField. -/
def TableReads [varve.Ext] : Prop := ∀ H st π m t (x : table.Table), CallsAre H → SetupOk st → Reached H st π m →
  m.table = some t → TableIs H t x → HeadOk st x.head ∧ ∀ v : Rows st, ∃ rw ∈ x.rows.val[v.val]?, RowOk st x.head rw ∧
    (∀ view j b, table.Row.check rw st x.head view j b ⦃ o =>
      (∀ y ∈ o, Reduced y.val) ∧ o.map (fun y => fvs y.val) =
        if rowOfView st.plan view.val = some rw.u.val then shows H π t x.head v j b.val else none ⦄) ∧
    ∀ view voters fields, table.Row.open rw st x.head view voters fields ⦃ o => (∀ y ∈ o, Reduced y.val) ∧
      o.map (fun y => fvs y.val) =
        if rowOfView st.plan view.val = some rw.u.val ∧ voters.length = st.t.val ∧ fields.length = st.t.val ∧ voters.val.Pairwise (·.val < ·.val) ∧
            ∀ k < voters.length, (shows H π t x.head v voters.val[k]! fields.val[k]!.val).isSome then
          let dec (j : F) := (decodeField st x.head voters.val[voters.val.findIdx (pt · = j)]!
            fields.val[voters.val.findIdx (pt · = j)]!.val).getD (∅, 0)
          some (padList (Table.opened (τ := types st) t (env H st π).pad v (pts voters.val) (fun j => (dec j).1)
            fun j => (dec j).2))
        else none ⦄

/-! ## What the parameters mean -/

/-- An honest post reads back. Let one process make a post, and let another have made the same step on the same joins
and counted posts. It reads the bytes (Log.RoundTrip) as the body that the machine made, with its own slice and, if it
is another member, its own part. -/
def ReadsBack : Prop := ∀ H st π π' id id' m x m' y r a s, Laws H → Ready H st π id → Ready H st π' id' →
  (phaseKeys H st π).isSome → Reached H st π m → next H st π m x = some (m', y) → Reached H st π' r →
  r.last = m'.last → r.joins = m'.joins → r.counted = m'.counted →
  let parts := partsBytes H st π m' y
  ∃ z ∈ bodyOf H st π' r π.me ⟨a, parts.map H.part, bodyBytes H st π m' y.2.1, s, parts[π'.me - 1]?, false⟩,
    z.1 = y.2.1 ∧ z.2.2 = y.2.2.2 π'.me ∧
    (π'.me ≠ π.me → (π'.me : F) ∈ members (env H st π) m' → z.2.1 = y.2.2.1 π'.me)

/-- The bytes under the digests of parts, files, slices and rows name their values, among values of one shape. -/
def OneToOne : Prop := ∀ st, SetupOk st →
  (∀ x y : Option (Part (model st) (types st)), (∀ z ∈ x, z.1.length = 1568) → (∀ z ∈ y, z.1.length = 1568) →
    partBytes x = partBytes y → x = y) ∧
  (∀ x y : File (model st) (types st), (∀ j, (x j).isSome = (y j).isSome) → (∀ j, ∀ z ∈ x j, z.1.length = 1568) →
    (∀ j, ∀ z ∈ y j, z.1.length = 1568) → fileBytes x = fileBytes y → ∀ j ∈ parties st, x j = y j) ∧
  (∀ nd (x y : Columns st → F), sliceBytes nd (some x) = sliceBytes nd (some y) → ∀ c, c.val < width st nd → x c = y c) ∧
  ∀ (t u : Table (model st) (Dig × Finset F) (List ℕ)) v, t.dealers = u.dealers → t.listed = u.listed →
    packF (leafList t v) = packF (leafList u v) →
    (∀ j ∈ t.dealers, (t.entry v j 0).2 = (u.entry v j 0).2 ∧
      (j ∉ low st.t.val t.dealers → (t.entry v j 0).1 = (u.entry v j 0).1)) ∧
    ∀ j ∈ others t, ∀ h ∈ t.listed, t.entry v j h = u.entry v j h

/-- The other inputs that the code hashes name their values one to one: the joins of a run (keys of fixed lengths), a
dealing's id (on the members, the dealer and the points that its response shows), counted ids, the listed files of an
echo, a table's ciphertexts and its head. The game's "digests are the objects" rests on these and on OneToOne. The root
names a table on the addresses in use alone, less the offsets of the first T dealers: no bytes hold these offsets (zero in each table that the machine builds),
the entries at helpers that are not listed, or the members
of the run apart from its digest. -/
def Encodings : Prop := ∀ st, SetupOk st →
  (∀ (x y : F → Option (List ℕ × List ℕ)) (L : ℕ),
    (∀ j, ∀ z ∈ x j, z.1.length = 1568 ∧ z.2.length = L) → (∀ j, ∀ z ∈ y j, z.1.length = 1568 ∧ z.2.length = L) →
    (present (parties st) x).flatMap (fun z => z.1.val :: (z.2.1 ++ z.2.2)) =
      (present (parties st) y).flatMap (fun z => z.1.val :: (z.2.1 ++ z.2.2)) → ∀ j ∈ parties st, x j = y j) ∧
  (∀ (M : Finset F) (i : F) (d e : Dealing (F := F) (types st)), M ⊆ (model st).committee () →
    (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) ++ packF (responses M i d).flatten =
      (parties st).flatMap (fun j => Log.bytesOf (e.1 j)) ++ packF (responses M i e).flatten →
    (∀ j ∈ parties st, d.1 j = e.1 j) ∧ ∀ x ∈ 0 :: following st.f.val M i, d.2 x = e.2 x) ∧
  (∀ x y : F → Option Dig,
    (present (parties st) x).flatMap (fun z => z.1.val :: Log.bytesOf z.2) =
      (present (parties st) y).flatMap (fun z => z.1.val :: Log.bytesOf z.2) → ∀ j ∈ parties st, x j = y j) ∧
  (∀ x y : F → Option Dig,
    (present (parties st) x).flatMap (fun z => Log.bytesOf z.2) ++ setBytes ((present (parties st) x).map (·.1.val)) =
      (present (parties st) y).flatMap (fun z => Log.bytesOf z.2) ++ setBytes ((present (parties st) y).map (·.1.val)) →
    ∀ j ∈ parties st, x j = y j) ∧
  (∀ t u : Table (model st) (Dig × Finset F) (List ℕ), t.dealers = u.dealers → t.listed = u.listed →
    (∀ j ∈ others t, ∀ h ∈ t.listed, (∃ c ∈ t.capsule j h, c.length = 1568) ∧ ∃ c ∈ u.capsule j h, c.length = 1568) →
    capsuleBytes t = capsuleBytes u → ∀ j ∈ others t, ∀ h ∈ t.listed, t.capsule j h = u.capsule j h) ∧
  ∀ (H : Calls) (t u : Table (model st) (Dig × Finset F) (List ℕ)), t.dealers ⊆ (model st).committee () →
    u.dealers ⊆ (model st).committee () → t.listed ⊆ (model st).committee () → u.listed ⊆ (model st).committee () →
    headBytes H t = headBytes H u →
      t.run.1 = u.run.1 ∧ t.dealers = u.dealers ∧ t.listed = u.listed ∧ t.coin = u.coin ∧
      H.capsules (capsuleBytes t) = H.capsules (capsuleBytes u)

/-- The number of dealers in the plan matters only once the dealers are fixed, so a whole run follows one plan. -/
def OnePlan : Prop := ∀ H st π m x, Reached H st π m →
  (∀ nd, number m.last ≤ 6 → next H st π m x =
    _root_.Seed.Session.round (plan H st nd) (env H st π) m (inboxOf H st π m x)) ∧
  ∀ m' y, 5 ≤ number m.last → next H st π m x = some (m', y) → m'.counted = m.counted

/-- A game whose matrices, orders, decoders and layout are the code's meets the premise Ok of Seed.Session.Frame.Claim and of
Seed.Session.Real.KClaim, with ε = 3329^-21 and η = 3329^-36, once each process stands at a party's point and the frame's own KEM is exact. KClaim reads not the
frame's KEM but its parameter kem, so a frame with an exact KEM of its own meets this premise, and the real KEM's
failures are KClaim's terms. That kem is the code's ML-KEM (CallsAre's H.kemKey, H.encaps and H.decaps) is not a
claim here. -/
def PlanFits : Prop := ∀ st, SetupOk st → ∀ (Pr : Type) [Fintype Pr] (A : _root_.Seed.Session.Kinds)
  (w : _root_.Seed.Session.Frame (model st) Pr A Key (Fin (dealtLen st + 35) → F) (Columns st) 36),
  w.base.check = check st → (∀ s M i, w.base.streamed s M i = (following st.f.val M i).toFinset) → w.base.low = low →
  (∀ r i j, (∀ ρ, w.attempt ρ = r.1 → w.point ρ = j → r.2 j = some (w.keys ρ) →
    ∀ c ∈ w.dealt r i j, w.decaps (.inl ρ) c.1 = c.2) ∧
    w.decaps (.inr ((model st).party r.1 j)) (w.filed r i j).1 = (w.filed r i j).2) →
  (∀ s, w.base.decCoin s = decCoin st ∧ w.base.decShown s = decShown st ∧ w.base.decCol s = decCol st ∧
    w.base.flat s = flat st ∧ w.base.unflat s = unflat st) → (∀ π, w.point π ∈ (model st).committee ()) →
  w.Ok st.n.val (st.n.val.choose (st.f.val + 2)) (1 / 3329 ^ 21) (1 / 3329 ^ 36)

/-- All claims on the session. -/
def Claim : Prop :=
  (∀ [varve.Ext], New ∧ Round ∧ Stops ∧ Finish ∧ Tells ∧ TableReads) ∧ ReadsBack ∧ OneToOne ∧ Encodings ∧ OnePlan ∧
    PlanFits

end Refine.Seed.Session
