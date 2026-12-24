import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Keys
import Seed.Statement.Phase

/-!
# A member of a batch refines the model's machine

The machine of Seed.Statement.PhaseMember has parameters: digests, a KEM, the check's matrices, orders, the layout of
lists, the forms that give keys, decoders and the coins that a batch seed gives. This file sets them from the code of
varve-keys, reads a delivery as the machine's inbox, writes the machine's post as bytes, and says when a member of the
code holds a state of the machine. The claims say that new, round and finish return on any delivery, that each round
gives the bytes of the machine's post or waits where it waits and keeps the relation (on a timely log it also waits for its own last post), which abort comes where no post
does, that a void batch names the parties that the machine's replay names and hands on the carry of its next batch,
that a batch with keys gives the machine's keys, that an honest post reads back as the post that the machine made, and
that the parameters meet the premises of the phase's game.

One member of the code runs one batch, and batch b of the machine is batch b + 1 of the code. The game takes digests as
the objects, and signatures and the secrets of the KEM as ideal. The step from hashes of bytes, ML-DSA and ML-KEM to
these is not in this file.
-/

noncomputable section
namespace Refine.Seed.Batch

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical
open _root_.Seed (through hankel Kem)
open _root_.Seed.Phase (Types Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot active nameOf
  runOf frameOf countedOf seedOf)
open Session (Wide wide Gives rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints decode
  words octets numbers sourceOf)

/-! ## Outside calls -/

/-- Pure functions for the calls of the session, and for the hashes of varve-keys that a batch uses. -/
structure Calls where
  S : Session.Calls
  batch : Dig → ℕ → List ℕ → Dig
  go : Dig → List ℕ → Dig
  read : List ℕ → Dig
  keyLeaf : Dig → ℕ → List ℕ → Dig
  keysRoot : Dig → Dig → Dig → Dig
  shown : Dig → Dig → Dig
  matrix : List ℕ → ℕ → ℕ → List F

/-- The code's calls return, with the values of H. -/
def CallsAre [varve_keys.Ext] (H : Calls) : Prop :=
  Session.CallsAre H.S ∧
  (∀ t n x, varve_keys.hash.batch t n x ⦃ d => dig d = H.batch (dig t) n.val (Rust.nats x.val) ⦄) ∧
  (∀ c b, varve_keys.hash.go c b ⦃ d => dig d = H.go (dig c) (Rust.nats b.val) ⦄) ∧
  (∀ b, varve_keys.hash.read b ⦃ d => dig d = H.read (Rust.nats b.val) ⦄) ∧
  (∀ r u b, varve_keys.hash.key_leaf r u b ⦃ d => dig d = H.keyLeaf (dig r) u.val (Rust.nats b.val) ⦄) ∧
  (∀ s r t, varve_keys.hash.keys_root s r t ⦃ d => dig d = H.keysRoot (dig s) (dig r) (dig t) ⦄) ∧
  (∀ t k, varve_keys.hash.shown t k ⦃ d => dig d = H.shown (dig t) (dig k) ⦄) ∧
  ∀ x i j, Gives (varve_keys.hash.matrix_entry x i j) 256#usize (H.matrix (Rust.nats x.val) i.val j.val)

variable (H : Calls) (st : setup.Setup)

/-! ## Sizes and types -/

/-- The number of keyed views. -/
abbrev keys : ℕ := st.plan.count.val
/-- With a active parties, one place of a sharing gives a - f values. -/
def yield (a : ℕ) : ℕ := max 1 (a - st.f.val)
/-- The places of a sharing: enough for 8,268 uniform values or 8,224 zeros a key. -/
def len (κ : Bool) (a : ℕ) : ℕ := (keys st * (if κ then 8224 else 8268) + yield st a - 1) / yield st a
/-- The columns of the squares. No list of keys needs more. -/
def width : ℕ := columnsOf st.f.val (keys st * 8224)
abbrev Places := Fin (keys st * 8268 + 1)
abbrev Columns := Fin (width st)
/-- A name, a ciphertext's key and the digests are the code's. A run is its digest with its members. The digest of a
slice is on the left, and the right holds the digest that a sender signed for slices with a body. A malformed post
stands as the digest that its sender signed. -/
abbrev types : Types where
  G := Fin (keys st * 8268 + 36) → F; Col := Columns st; I := Places st; V := Fin (keys st * 8268)
  Dg := Fin (keys st * 44); Tl := Fin (keys st * 205); Bs := Key; Sd := Wide; Cn := Key; EK := List ℕ; DK := List ℕ
  Ct := List ℕ; Key := Key; Name := Dig; Run := Dig × Finset F; PartD := Dig; Id := Dig; Counted := Dig
  SliceD := Dig ⊕ Dig; Read := Dig; Go := Dig; Root := Dig; Junk := Dig; k := 36; f := st.f.val
def committee : Finset F := (parties st).toFinset

/-! ## Layouts -/

variable {st}
/-- The list of n values that the slots hold, cut into rows of w columns. -/
def listAt (w n : ℕ) (y : Slot (types st) → F) : List F := (List.range n).map fun i =>
  if h : i / w < st.f.val + 1 ∧ i % w < width st then y (⟨i / w, h.1⟩, ⟨i % w, h.2⟩) else 0
def squaresList (y : Slot (types st) → F) : List F := listAt (width st) (keys st * 8224) y
/-- The ranks of the views that get a key: every square has a root or is 0, and at most 32 are 0. -/
def ranks (y : Slot (types st) → F) : List ℕ :=
  (List.range (keys st)).filter fun r => (secretWith [] ((squaresList y).drop (8224 * r))).isSome
/-- The columns of the list of keys and offsets, 1,229 values a key. -/
def keysWidth (y : Slot (types st) → F) : ℕ := columnsOf st.f.val ((ranks y).length * 1229)
/-- The seed of the matrix of rank r, in 32 bytes. -/
def rhoBytes (ω : Fin (keys st * 44) → F) (r : ℕ) : List ℕ := List.ofFn fun i : Fin 32 =>
  (_root_.Seed.Keys.rho fun l => (List.ofFn ω).getD (44 * r + l.val) 0).val / 256 ^ i.val % 256
/-- From points a of the uniform values and t of the tails, rank by rank: the points of Â ∘ NTT(s) + NTT(e), and of
pack(s) less the tail. -/
def keysList (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F)
    (x : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F)) : List F := (ranks y).flatMap fun r =>
  let b := (secretWith ((List.ofFn x.1).drop (8224 * r)) ((squaresList y).drop (8224 * r))).getD []
  (List.finRange 4).flatMap (fun i => List.ofFn (∑ j : Fin 4,
      baseMul (block (H.matrix (rhoBytes ω r) i.val j.val) 0) (nttOne (block b j.val)) +
        nttOne (block b (4 + i.val)))) ++
    List.ofFn fun g : Fin 205 => _root_.Seed.Keys.pack (kvec b) g - (List.ofFn x.2).getD (205 * r + g.val) 0
/-- That list in its slots. It is affine in x (the claim Affine). -/
def keysAt (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F)
    (x : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F)) (s : Slot (types st)) : F :=
  if s.2.val < keysWidth y then (keysList H y ω x).getD (s.1.val * keysWidth y + s.2.val) 0 else 0
/-- The linear map that agrees with g less g 0 on the unit vectors. -/
def linearPart {A B M : Type} [Fintype A] [Fintype B] [AddCommGroup M] [Module F M] (g : (A → F) × (B → F) → M) :
    ((A → F) × (B → F)) →ₗ[F] M :=
  ((Pi.basisFun F A).constr F fun v => g (Pi.single v 1, 0) - g 0).coprod
    ((Pi.basisFun F B).constr F fun v => g (0, Pi.single v 1) - g 0)
/-- The key of rank r in the opened list l: the encapsulation key and the offset. -/
def keyAt (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F) (l : Slot (types st) → F) (r : ℕ) :
    Option (List ℕ × List F) := ((ranks y).idxOf? r).map fun k =>
  let v := (listAt (keysWidth y) ((ranks y).length * 1229) l).drop (1229 * k)
  (packF (v.take 1024) ++ rhoBytes ω r, (v.drop 1024).take 205)
/-- The bytes of a leaf: the key and the packed offset, or none. -/
def leafBytes (k : Option (List ℕ × List F)) : List ℕ := (k.map fun x => x.1 ++ packF x.2).getD []
/-- The view of rank r. -/
def viewOf (st : setup.Setup) (r : ℕ) : ℕ := st.plan.first.val + r * st.plan.every.val
def keyLeaves (run : Dig) (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F) (l : Slot (types st) → F) : List Dig :=
  (List.range (keys st)).map fun r => H.keyLeaf run (viewOf st r) (leafBytes (keyAt y ω l r))

/-! ## Bytes -/

/-- A point of a sharing with n places, and its 36 blinding values. -/
def pointList (n : ℕ) (y : Point F (types st)) : List F := (List.ofFn y.1).take n ++ List.ofFn (n := 36) y.2
def pointOf (st : setup.Setup) (n : ℕ) (l : List F) : Point F (types st) :=
  (fun c => if c.val < n then l.getD c.val 0 else 0, fun c => l.getD (n + c.val) 0)
/-- A part among a active parties: the ciphertext, then the rest of each sharing. Bytes of another length than a
ciphertext's stand for a whole part that is malformed. -/
def partBytes (a : ℕ) : Option (Part F (types st)) → List ℕ
  | none => []
  | some (c, r) => if c.length = 1568 then
      c ++ [false, true].flatMap fun κ => ((r κ).map fun y => packF (pointList (len st κ a) y)).getD [] else c
/-- The nodes at which dealer i among the members M shows its response. A sharing of zeros shows none at 0. -/
def shownAt (st : setup.Setup) (M : Finset F) (i : F) (κ : Bool) : List F :=
  if κ then following (2 * st.f.val) M i else 0 :: following st.f.val M i
def responses (M : Finset F) (i : F) (d : Dealing F (types st)) : List (List F) :=
  [false, true].flatMap fun κ => (shownAt st M i κ).map fun x => List.ofFn (n := 36) (d.2 κ x)
def sliceBytes (w : ℕ) (z : Option (Columns st → F)) : List ℕ := (z.map fun y => packF ((List.ofFn y).take w)).getD []
def columns (st : setup.Setup) (l : List F) (c : Columns st) : F := l.getD c.val 0
/-- The digest that party j signed for its slices y under the digest c of the dealings. -/
def spreadId (st : setup.Setup) (c : Dig) (j : F) (y : F → Dig ⊕ Dig) : Dig := (y 0).elim
  (fun _ => H.S.post c j.val ([20, st.n.val] ++ (parties st).flatMap fun r => Log.bytesOf ((y r).elim id id))) id

/-! ## The machine's parameters -/

variable (st)
def check (M : Finset F) (κ : Bool) (g : Fin (keys st * 8268 + 36) → F) : (Places st → F) →ₗ[F] (Fin 36 → F) :=
  hankel 36 g ∘ₗ .pi fun c : Places st => if c.val < len st κ M.card then .proj c else 0
/-- Value v comes from the place v mod len at the power ⌊v / len⌋. -/
def placeOf (κ : Bool) (M : Finset F) (v : ℕ) : Places st × ℕ :=
  (.ofNat _ (v % len st κ M.card), v / len st κ M.card)
def square (s : Slot (types st)) : Option (Fin (keys st * 8268)) :=
  if h : s.1.val * width st + s.2.val < keys st * 8224 then
    some ⟨s.1.val * width st + s.2.val, h.trans_le (Nat.mul_le_mul_left _ (by norm_num))⟩ else none
def mask (M : Finset F) (s : Slot (types st)) : Places st × ℕ :=
  ((square st s).map fun v => placeOf st true M v.val).getD (0, 0)
def digit (d : Fin (keys st * 44)) : Fin (keys st * 8268) := ⟨keys st * 8224 + d.val, by omega⟩
def decDigits (posts : F → Option (Fin (keys st * 44) → F)) : Option (F → Fin (keys st * 44) → F) :=
  (decode st (keys st * 44) fun h => (posts h).map List.ofFn).map fun W x i => (W x).getD i.val 0
/-- Slices of the squares, or of the keys that the squares y give. A slice counts only if it is zero outside the
columns in use. -/
def decCol (y : Option (Slot (types st) → F)) (posts : F → Option (Columns st → F)) : Option (F → Columns st → F) :=
  let w := (y.map keysWidth).getD (width st)
  (decode st w fun h => ((posts h).filter fun z => ∀ c, w ≤ c.val → z c = 0).map fun z => (List.ofFn z).take w).map
    fun W x => columns st (W x)

/-- The root and the run of the table that the chain fixed. -/
structure Ground where
  (root run : Dig)
variable (γ : Ground)

/-- The plan for a active parties and slices of w columns. Only the digests of parts read a, and only those of slices
read w, since both are packed at their lengths. -/
def plan (a w : ℕ) : Plan F (types st) where
  committee := committee st
  T := st.t.val
  timely := st.plan.timely
  «name» b X := H.batch γ.root (b.val + 1) (setOfPoints X)
  run n x := (H.S.run n ((present (parties st) x).flatMap fun y => y.1.val :: y.2), {j ∈ committee st | (x j).isSome})
  part y := H.S.part (partBytes a y)
  id r i d := H.S.post r.1 i.val ([18, st.n.val] ++ (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) ++
    packF (responses r.2 i d).flatten)
  junk _ _ u := u
  junky d := ∃ b, unpackF b (width st) = none ∧ d = .inl (H.S.part b)
  blank := 0
  counted r x := H.S.counted r.1 ((present (parties st) x).flatMap fun y => y.1.val :: Log.bytesOf y.2)
  slice z := .inl (H.S.part (sliceBytes w z))
  read c x := H.read ((present (parties st) x).flatMap fun y => Log.bytesOf (spreadId H st c y.1 y.2))
  go c y := H.go c (packF (squaresList y))
  root y ω l := H.shown γ.root (H.keysRoot (dig st.sid) γ.run (nodeAt H.S.node (keyLeaves H γ.run y ω l) 1))
  kem := ⟨fun s => (H.S.kemKey s, H.S.kemExpanded s), H.S.encaps, H.S.decaps⟩
  check := check st
  streamed M d i := (following d M i).toFinset
  place M v := placeOf st false M v.val
  mask := mask st
  square := square st
  digit := digit st
  lin y ω := linearPart (keysAt H y ω)
  const y ω := keysAt H y ω 0
  decDigits := decDigits st
  decCol := decCol st

/-- What a batch seed s of party i gives: the seed of its key under the batch's name, and its coins under the run's
digest. -/
def tables : _root_.Seed.Phase.Tables F (types st) where
  kemSeed n i s := H.S.drawWide s i.val n 0 0
  coins r i s j := H.S.drawKey s i.val r.1 1 j.val
  values r i s := (pointOf st (len st false r.2.card) (H.S.drawValues s i.val r.1 4 0 (len st false r.2.card))).1
  blind r i s c := (H.S.drawValues s i.val r.1 2 0 36).getD c.val 0
  stream r κ i j k := pointOf st (len st κ r.2.card) (H.S.stream r.1 κ.toNat i.val j.val k (len st κ r.2.card + 36))
  weigh r κ i d c := (H.S.weigh r.1 κ.toNat i.val ((parties st).map d) (len st κ r.2.card + 35)).getD c.val 0

/-- One party in the phase: its number, the phase's seed, and its points of the tails, or none. -/
structure Process where
  me : ℕ
  seed : Key
  tails : List F
variable (π : Process)
def env : Env F (types st) where
  me := π.me
  seed n := H.S.drawKey π.seed π.me n 8 0
  tails := if π.tails = [] then none else some fun i => π.tails.getD i.val 0
/-- The phase's signing key, or none if ML-DSA's key generation fails. -/
def signer : Option ext.SigningKey := (H.S.phasePair (H.S.drawKey π.seed π.me (dig st.sid) 6 0)).map (·.1)

variable (m : Member F (types st))
def activeOf : Finset F := committee st \ m.out
/-- The plan under which m runs. Slices hold squares until T go signatures came, and then keys. -/
def planOf : Plan F (types st) :=
  plan H st γ (activeOf st m).card (if m.went then keysWidth (m.squares.getD 0) else width st)

/-! ## A delivery as an inbox -/

def number : Step → ℕ
  | .join => 17 | .deal => 18 | .state => 19 | .spread => 20 | .gather => 21 | .decide => 22 | .reveal => 23
  | .digits => 24 | .spreadKeys => 25 | .gatherKeys => 26 | .show => 27
/-- A part that came to a member that is a node of the sharings κ with node κ. An empty part is none, and malformed
bytes get a shape that fails the check. -/
def partOf (a : ℕ) (node : Bool → Prop) (b : List ℕ) : Option (Part F (types st)) :=
  let size κ := if node κ then 0 else packedLen (len st κ a + 36)
  let rest κ := unpackF ((b.drop (1568 + if κ then size false else 0)).take (size κ)) (len st κ a + 36)
  if b = [] then none
  else if b.length = 1568 + size false + size true ∧ ∀ κ, node κ ∨ (rest κ).isSome then
    some (b.take 1568, fun κ => if node κ then none else (rest κ).map (pointOf st (len st κ a)))
  else some (b, fun κ => if b.length ≠ 1568 ∧ node κ then some 0 else none)
/-- The digests of the parts, by party. -/
def digestsOf (l : List Dig) (j : F) : Dig := Session.digestsOf H.S st l j
/-- Party i's post x of the step s, as the machine reads it. The body follows from what i signed alone. A part or slice
that did not come gets one with another digest, and the part useless stands for bytes that came and are of no use, or for a malformed post that does not name one part for each party. -/
def bodyOf (s : Step) (i : F) (x : Log.Message) : Got F (types st) :=
  let M := activeOf st m
  let b := x.body
  let plain (y : Body F (types st)) : Got F (types st) := (y, none, none)
  let useless : Option (Part F (types st)) := some ([], fun _ => none)
  let bad : Got F (types st) := (.malformed s x.id, if x.parts.length = st.n.val ∧ x.part = none then none else useless, none)
  let d := digestsOf H st x.parts
  match s with
  | .join => if b.length = 1568 ∧ H.S.kemValid b then plain (.join b) else bad
  | .deal => match (if x.parts.length = st.n.val then unpackF b ((3 * st.f.val + 1) * 36) else none) with
    | some l => (.deal (d, fun κ y c => if y ∈ shownAt st M i κ then
          l.getD (36 * ((if κ then st.f.val + 1 else 0) + (shownAt st M i κ).idxOf y) + c.val) 0 else 0),
        x.part.elim (if d π.me = H.S.part [] then some ([0], fun _ => none) else none)
          (partOf st M.card fun κ => (π.me : F) ∈ shownAt st M i κ), none)
    | none => bad
  | .state => plain (.state fun j =>
      let a := 49 * (rising M).idxOf j
      if b.length = 49 * M.card ∧ j ∈ M ∧ (b.getD a 0 = 1 ∨ b.getD a 0 = 2) then
        some (decide (b.getD a 0 = 1), digIn b (a + 1)) else none)
  | .spread => if x.parts.length ≠ st.n.val then bad else
      let y : Body F (types st) := .spread fun j => if j = 0 ∧ b ≠ [] then .inr x.id else .inl (d j)
      match x.part.map (unpackF · (width st)) with
      | none => (y, none, if d π.me = H.S.part [] then some 0 else none)
      | some none => (y, useless, none)
      | some (some l) => (y, none, some (columns st l))
  | .gather => plain (.gather (if 48 ≤ b.length then
      some (digIn b 0, (unpackF (b.drop 48) (width st)).map (columns st)) else none))
  | .decide => if x.parts = [] ∧ b = [] then plain (.decide none)
      else if x.parts = [] ∧ b.length = 48 then plain (.decide (some (digIn b 0))) else bad
  | .reveal => if b.length = 32 then plain (.reveal (keyIn b 0)) else bad
  | .digits => ((unpackF b (keys st * 44)).map fun l => plain (.digits fun c => l.getD c.val 0)).getD bad
  | .spreadKeys => (.spreadKeys (if x.parts = [] then none else some fun j => .inl (d j)), none,
      (x.part.bind (unpackF · (keysWidth (m.squares.getD 0)))).map (columns st))
  | .gatherKeys => plain (.gatherKeys ((unpackF b (keysWidth (m.squares.getD 0))).map (columns st)))
  | .show => plain (.show (digIn b 0))

def contextOf : Ctx (types st) → Dig
  | .name n => n | .run r => r.1 | .counted c => c | .go g => g | .sid => dig st.sid
/-- What the machine's state does not show: the last post before a seed left, the first post of each step and sender
that the member noted, and the deliveries that it read. -/
structure Trail where
  posted : Option Step := none
  first : Step → F → Option Log.Message := fun _ _ => none
  read : List (List ℕ) := []
variable (c : session.Carry) (t : Trail) (b : List ℕ)
/-- The post of the active party j for the step s in the delivery b, under the context k and the keys of the carry. A
post that names parts at a step that has none loses its body. -/
def postOf (k : Ctx (types st)) (s : Step) (j : F) : Option Log.Message :=
  if j ∈ activeOf st m then
    ((Log.posts H.S.toCalls st.n.val c.keys (contextOf st k) (number s) π.me b).bind (Log.inbox b · j)).map fun x =>
      if number s ∉ [18, 20, 25] ∧ x.parts ≠ [] then { x with body := [] } else x
  else none
/-- The inbox that reads each step s under the context k s. A post has a second one if the delivery marks it, or if the
member noted one with another digest before. -/
def inboxAt (k : Step → Ctx (types st)) : Inbox F (types st) :=
  (fun s j => (postOf H st π m c b (k s) s j).map fun x => (k s, bodyOf H st π m s j x),
    fun s j => ((postOf H st π m c b (k s) s j).filter fun x => x.twice ∨ ∃ y ∈ t.first s j, y.id ≠ x.id).map fun x =>
      (k s, if (bodyOf H st π m s j x).1 = .malformed s 0 then .malformed s 1 else .malformed s 0))
open _root_.Seed.Phase (context catchUp recorded) in
/-- The contexts under which the member reads. At the end of a void batch it reads dealings and statements under the run
of the joins that came late, and slices and results under the digest of the dealings that it has then noted. -/
def contexts (s : Step) : Ctx (types st) :=
  let q := planOf H st γ m
  let k := context q (catchUp q m (inboxAt H st π m c t b (context q m)))
  if m.last ≠ some .reveal then context q m s
  else if s = .spread ∨ s = .gather then .counted (recorded q (catchUp q m (inboxAt H st π m c t b k))) else k s
def inboxOf : Inbox F (types st) := inboxAt H st π m c t b (contexts H st γ π m c t b)
/-- One round of the machine on the delivery b. -/
def next : _root_.Seed.Phase.Out F (types st) :=
  _root_.Seed.Phase.round (planOf H st γ m) (tables H st) (env H st π) m (inboxOf H st γ π m c t b)
/-- The trail after a round that leads to m'. -/
def trailTo (m' : Member F (types st)) : Trail where
  posted := if m'.last = some .reveal then t.posted else m'.last
  first s j := t.first s j <|>
    if (m'.seen s j).isSome then postOf H st π m c b (contexts H st γ π m c t b s) s j else none
  read := b :: t.read
/-- The machine's state at the start of the batch that the carry names. -/
def start : Member F (types st) := { batch := .ofNat _ (c.batch.val - 1), out := pts c.faulty.val }
/-- The states of this batch that the machine reaches on any deliveries. -/
inductive Reached : Member F (types st) → Trail → Prop
  | start : Reached (start st c) {}
  | step {m t m' y} (b : Slice U8) : Reached m t → (m.last = none ∨ (Log.entriesFrom (Rust.nats b.val) 0).isSome) →
      next H st γ π m c t (Rust.nats b.val) = some (m', y) → m'.last ≠ none →
      Reached m' (trailTo H st γ π m c t (Rust.nats b.val) m')

/-! ## Collisions

The code tells posts apart by the digests that were signed, and the machine by what they say. The two agree unless two
different inputs of H(post; ·) that the member has read or formed have one digest. -/

/-- The noted post of party j for the step s has the digest d, but it is not the post y. -/
def Differs (s : Step) (j : F) (d : Dig) (y : Ctx (types st) × Body F (types st)) : Prop :=
  ∃ x ∈ t.first s j, x.id = d ∧ m.seen s j ≠ some y
/-- A post that the member notes now has the digest of the one that it noted before, and says something else. -/
def Repeats : Prop := ∃ s j, (m.last = some s ∨ m.last = some .reveal) ∧
  let k := contexts H st γ π m c t b s
  ∃ x ∈ postOf H st π m c b k s j, Differs st m t s j x.id (k, (bodyOf H st π m s j x).1)
open _root_.Seed.Phase (catchUp recorded view seedsIn keyPair trueDeal trueSlices) in
/-- A noted join, dealing or post of slices has the digest of the one that the shown seeds give, and is another. -/
def Mimics : Prop :=
  let q := planOf H st γ m
  let x := inboxOf H st γ π m c t b
  let n := catchUp q m x
  let u := trailTo H st γ π m c t b n
  let sd := seedsIn q m (view q m x).1
  ∃ j, (∃ s ∈ sd j, let ek := (keyPair q (tables H st) (nameOf q n) j s).1
      Differs st n u .join j (Log.idOf H.S.toCalls (nameOf q n) j.val 17 ek []) (.name (nameOf q n), .join ek)) ∨
    (∃ d ∈ trueDeal q (tables H st) n sd j, Differs st n u .deal j (q.id (runOf q n) j d) (.run (runOf q n), .deal d)) ∨
    let y r := q.slice (trueSlices q (tables H st) n sd j r)
    Differs st n u .spread j (spreadId H st (recorded q n) j y) (.counted (recorded q n), .spread y)
/-- At a step that reads parts, two heads of a sender in the delivery have the digest of the post whose part came. -/
def Clashes : Prop := ∃ s ∈ m.last, number s ∈ [18, 20, 25] ∧
  let k := contexts H st γ π m c t b s
  ∃ j, ∃ x ∈ postOf H st π m c b k s j, x.part.isSome ∧ Log.Clash H.S.toCalls (contextOf st k) j.val b x.id
/-- Party j's head h came in one of the deliveries bs. -/
def Came (bs : List (List ℕ)) (j : F) (h : List ℕ) : Prop :=
  ∃ b ∈ bs, ∃ es ∈ Log.entriesFrom b 0, ∃ e ∈ es, e.sender = j.val ∧ Log.within b e.head = h
/-- The member noted j's post of the step s under a context k, some head h' of j came in bs, and the head h under the digest d is another input
of H(post; ·) than h' under k, with the same value. -/
def Meets (bs : List (List ℕ)) (s : Step) (j : F) (d : Dig) (h : List ℕ) : Prop :=
  ∃ k y h', m.seen s j = some (k, y) ∧ Came bs j h' ∧ (d, h) ≠ (contextOf st k, h') ∧
    H.S.post d j.val h = H.S.post (contextOf st k) j.val h'

/-! ## A post as bytes -/

/-- The body that the member posts as it reaches the state m. -/
def bodyBytes : Body F (types st) → List ℕ
  | .join ek => ek
  | .deal d => packF (responses (activeOf st m) π.me d).flatten
  | .state x => (rising (activeOf st m)).flatMap fun i => match x i with
    | some (b, id) => (if b then 1 else 2) :: Log.bytesOf id
    | none => 0 :: List.replicate 48 0
  | .gather x => (x.map fun y => Log.bytesOf y.1 ++ sliceBytes (width st) y.2).getD []
  | .decide x => (x.map Log.bytesOf).getD []
  | .reveal s => keyBytes s
  | .digits x => packF (List.ofFn (n := keys st * 44) x)
  | .gatherKeys x => sliceBytes (keysWidth (m.squares.getD 0)) x
  | .show x => Log.bytesOf x
  | _ => []
/-- One part for each party in a dealing and in a spread of slices, and else none. -/
def partsBytes (y : Post F (types st)) : List (List ℕ) := match y.2.1 with
  | .deal _ => (parties st).map fun j => partBytes (activeOf st m).card (y.2.2.1 j)
  | .spread _ => (parties st).map fun j => sliceBytes (width st) (y.2.2.2 j)
  | .spreadKeys (some _) => (parties st).map fun j => sliceBytes (keysWidth (m.squares.getD 0)) (y.2.2.2 j)
  | _ => []
def last : ℕ := (m.last.map number).getD 0
def hedgeSeed : Key := H.S.drawKey π.seed π.me (nameOf (planOf H st γ m) m) 3 0
/-- The reply, signed with the lasting key on the root and else with the phase's, or none if signing fails. -/
def reply (lasting phase : ext.SigningKey) (y : Post F (types st)) : Option (List ℕ) :=
  Log.written H.S.toCalls (if last st m = 27 then lasting else phase) π.me (contextOf st y.1) (last st m)
    (bodyBytes st π m y.2.1) (partsBytes st m y)
    (H.S.drawKey (hedgeSeed H st γ π m) π.me (nameOf (planOf H st γ m) m) 9 (last st m))

/-! ## A member of the code holds a state of the machine -/

def stepNumber : Option varve_keys.batch.Step → ℕ
  | none => 0 | some .Join => 17 | some .Deal => 18 | some .State => 19 | some .Spread => 20 | some .Gather => 21
  | some .Decide => 22 | some .Reveal => 23 | some .Digits => 24 | some .SpreadKeys => 25 | some .GatherKeys => 26
  | some .Show => 27
/-- A member's points of the two sharings, each cut to its length. -/
def sharesList (a : ℕ) (y : Bool → Places st → F) : List (List ℕ) :=
  [false, true].map fun κ => residues ((List.ofFn (y κ)).take (len st κ a))
/-- The code's keys hold those of the opened list: for each rank its session, run, view, key and offset, and the tree. -/
def KeysAre (k : varve_keys.key.Keys) : Prop :=
  let y := m.squares.getD 0; let ω := m.digits.getD 0; let l := m.opened.getD 0
  k.sid = st.sid ∧ dig k.run = γ.run ∧
  k.keys.val.map (·.map fun x => ((x.sid, dig x.run), x.view.val, octets x.ek, words x.offset)) =
    (List.range (keys st)).map (fun r => (keyAt y ω l r).map fun x => ((st.sid, γ.run), viewOf st r, x.1, residues x.2)) ∧
  k.tree.val.map dig = nodesOf H.S.node (keyLeaves H γ.run y ω l)
/-- The record holds the first post of each noted step and sender, in some order, and marks the senders of second
posts. -/
def Recorded (r : varve_keys.blame.Record) : Prop :=
  (r.val.map fun e => (e.step.val, e.sender.val, dig e.id, octets e.body)).Perm
    ([Step.join, .deal, .state, .spread, .gather, .decide].flatMap fun s =>
      (present (parties st) (t.first s)).map fun y => (number s, y.1.val, y.2.id, y.2.body)) ∧
  ∀ j, j ∈ m.twice ↔ ∃ e ∈ r.val, e.twice ∧ pt e.sender = j

open _root_.Seed.Phase (context sharing extract) in
/-- Field by field, with n the number of the last step and c the carry with which the member began. The code drops its
own points at its statement, the held posts when it extracts, points, tails and the seeds of the batch and the phase (not that of its signatures' coins) with its slices of the keys, and
the phase's signing key with its last post under that key. -/
def Holds (r : varve_keys.batch.Member) : Prop :=
  let q := planOf H st γ m
  let e := env H st π
  let n := last st m
  let A := activeOf st m
  let base := nameOf q m
  let run := runOf q m
  r.me.val = π.me ∧ stepNumber r.last = n ∧
  dig r.context = (m.last.map fun s => contextOf st (context q m s)).getD base ∧
  dig r.base = base ∧ dig r.run = γ.run ∧ dig r.table_root = γ.root ∧ words r.active = numbers A ∧
  sourceOf r.seed = (if n < 25 then (seedOf q e m, π.me, base) else 0) ∧
  sourceOf r.hedge = (hedgeSeed H st γ π m, π.me, base) ∧
  r.frame.map (fun x => (dig x.run, x.n, words x.members, x.keys.val.map octets,
      x.sharings.val.map fun s => (s.degree.val, s.len.val, s.zero))) =
    m.joins.map (fun J => (run.1, st.n, numbers A, (present (rising A) J).map (·.2),
      [(st.f.val, len st false A.card, false), (2 * st.f.val, len st true A.card, true)])) ∧
  r.own.val.map (words ·.val) = (if t.posted = some .deal then sharesList st A.card fun κ =>
    (sharing q (tables H st) (frameOf q m) e.me (seedOf q e m) κ e.me).1 else []) ∧
  r.held.val.map (fun x => (x.dealer.val, dig x.id, x.parts.val.map dig, x.sums.val.map words,
      x.shares.map (·.val.map (words ·.val)), x.passed.val, words x.complaints)) =
    (if t.posted = some .state then (present (rising A) m.held).map fun y =>
      (y.1.val, q.id run y.1 y.2, (parties st).map y.2.1, (responses A y.1 y.2).map residues,
        (m.shares y.1).map (sharesList st A.card), 0, []) else []) ∧
  dig r.counted = (if m.values.isSome then countedOf q m else base) ∧
  words r.values.val = (if m.values.isSome ∧ n < 25 then
    residues ((List.range (yield st A.card * len st false A.card)).map fun v =>
      extract A m.shares false (placeOf st false A v)) else []) ∧
  words r.squares = (m.squares.map fun y => residues (squaresList y)).getD [] ∧
  Rust.nats r.ranks.val = (if 25 ≤ n then ranks (m.squares.getD 0) else []) ∧
  r.seeds.val.map (Rust.nats ·.val) =
    (if 25 ≤ n then (ranks (m.squares.getD 0)).map (rhoBytes (m.digits.getD 0)) else []) ∧
  (r.carry.sid = c.sid ∧ r.carry.run = c.run) ∧ r.carry.batch = c.batch ∧ r.carry.faulty = c.faulty ∧ r.carry.keys = c.keys ∧
  sourceOf r.carry.seed = (if n < 25 then sourceOf c.seed else 0) ∧
  words r.carry.tails.val = (if n < 25 then words c.tails.val else []) ∧
  r.signer = (if n < 26 then signer H st π else none) ∧ Recorded st m t r.record ∧
  if n = 27 then ∃ k ∈ r.keys, KeysAre H st γ m k else r.keys = none

/-- The carry belongs to the process: its seed, its tails, a key for each party of its ring, and the session's name. -/
def Fits : Prop :=
  sourceOf c.seed = (π.seed, π.me, dig st.sid) ∧ words c.tails.val = residues π.tails ∧
  (π.tails = [] ∨ π.tails.length = keys st * 205) ∧ Log.KeysOk c.keys ∧ c.sid = st.sid
/-- The carry names a batch from 1 to f + 1, at most f distinct parties that are left out, not this one, and the table's
run, and each active party has a key in its ring. The plan has a keyed view. -/
def Admits : Prop :=
  1 ≤ c.batch.val ∧ c.batch.val ≤ st.f.val + 1 ∧ c.faulty.val.Nodup ∧ c.faulty.length ≤ st.f.val ∧
  (∀ j ∈ c.faulty.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) ∧ 1 ≤ π.me ∧ π.me ≤ st.n.val ∧ π.me ∉ words c.faulty ∧
  dig c.run = γ.run ∧ (∀ j ∈ numbers (activeOf st (start st c)), j ∈ words c.keys.parties) ∧ keys st ≠ 0
/-- Words have 64 bits, the setup is as Setup::new makes it, the calls keep Session.Laws, a key that passes the input check has 1,568 bytes, and the
digest of an empty part is neither that of one zero byte nor that of a slice of zeros. -/
def Ready : Prop :=
  2 ^ 63 ≤ Usize.max ∧ SetupOk st ∧ Log.KeysOk st.keys ∧ Session.Laws H.S ∧ (∀ k, H.S.kemValid k → k.length = 1568) ∧
  H.S.part [] ≠ H.S.part [0] ∧ H.S.part [] ≠ H.S.part (packF (List.replicate (width st) 0))

open _root_.Seed.Phase (joinsIn view) in
/-- The abort where the machine posts nothing. -/
def refusal : Abort :=
  let q := planOf H st γ m
  if m.last = some .join ∧ ∀ j ∈ activeOf st m, (joinsIn q m (view q m (inboxOf H st γ π m c t b)).1 j).isSome then
    .Order else .TooFew
open _root_.Seed.Phase (context) in
/-- On a timely log, at a step other than decide, reveal and show, the framing is whole, the delivery lacks the member's own last
post, and fewer than T active parties signed void. -/
def Early : Prop :=
  let q := planOf H st γ m
  st.plan.timely ∧ (∃ s ∈ m.last, s ≠ .decide ∧ s ≠ .reveal ∧ s ≠ .show ∧ postOf H st π m c b (context q m s) s π.me = none) ∧
  Log.entriesFrom b 0 ≠ none ∧
  ((activeOf st m).filter fun j => ∃ y ∈ postOf H st π m c b (.name (nameOf q m)) .decide j, y.parts = [] ∧ y.body = []).card < st.t.val
/-- On a timely log, the delivery lacks the member's own seed, or its framing breaks. The seed alone passes this test, so one position for all
stays the caller's duty. -/
def Unshown : Prop := st.plan.timely ∧
  (Log.entriesFrom b 0 = none ∨ postOf H st π m c b (.name (nameOf (planOf H st γ m) m)) .reveal π.me = none)
/-- The list l with the members of p that it lacks, in turn. -/
def addNew (l p : List ℕ) : List ℕ := p.foldl (fun l x => if x ∈ l then l else l ++ [x]) l
/-- A member whose batch ended void holds no point, tail, signing key or keys and no seed but that of its signatures' coins, and its carry is empty. -/
def Spent (r : varve_keys.batch.Member) : Prop :=
  r.last = some .Show ∧ sourceOf r.seed = 0 ∧ r.own.val = [] ∧ r.held.val = [] ∧ r.values.val.val = [] ∧
  r.signer = none ∧ r.keys = none ∧ sourceOf r.carry.seed = 0 ∧ r.carry.tails.val.val = [] ∧
  r.carry.keys.parties.val = [] ∧ r.carry.keys.keys.val = [] ∧ (dig r.carry.sid = 0 ∧ dig r.carry.run = 0) ∧ r.carry.batch.val = 0 ∧
  r.carry.faulty.val = []

/-! ## The claims on the code -/

/-- A new member holds the machine's first state of its batch, if the carry is admitted and the phase's key can be made,
and else the carry comes back as it was, with its seed and tails, which the caller must then drop or use. -/
def New [varve_keys.Ext] : Prop := ∀ H st γ π (me : U16) (x : table.Table) c, CallsAre H → SetupOk st →
  table.Table.root x ⦃ d => dig d = γ.root ⦄ → x.head.sid = st.sid ∧ dig x.head.run = γ.run → me.val = π.me → Fits st π c →
  c.faulty.length < 2 ^ 16 →
  varve_keys.batch.Member.new st me x c ⦃ o =>
    if Admits st γ π c ∧ (signer H st π).isSome then ∃ r, o = .Ok r ∧ Holds H st γ π (start st c) c {} r else o = .Err c ⦄

/-- A table or a carry that holds another name than the setup's, or a carry of another party, gives no member but the carry back, and a member with a carry of another name refuses step, round
and finish, and changes nothing. Only the name is tested, so the caller gives a member one setup and one identity in all its calls. -/
def Other [varve_keys.Ext] : Prop := ∀ st : setup.Setup,
  (∀ me (x : table.Table) c, x.head.sid ≠ st.sid → varve_keys.batch.Member.new st me x c = .ok (.Err c)) ∧
  (∀ me (x : table.Table) (c : session.Carry), SetupOk st → table.Table.root x ⦃ _ => True ⦄ →
    c.faulty.length < 2 ^ 16 → c.sid ≠ st.sid ∨ c.seed.owner ≠ me → varve_keys.batch.Member.new st me x c ⦃ o => o = .Err c ⦄) ∧
  ∀ (r : varve_keys.batch.Member) id b, r.carry.sid ≠ st.sid → varve_keys.batch.Member.step r st id b = .ok (.Err .Order, r) ∧
    varve_keys.batch.Member.finish r st b = .ok (.Err .Order, r) ∧ ∀ H, CallsAre H → SetupOk st → Log.KeysOk r.carry.keys →
      varve_keys.batch.Member.round r st id b ⦃ o => o = (.Err .Order, r) ∨ o = (.Err .TooFew, r) ⦄

/-- After a seed or the root has left, a round changes nothing: Malformed if the framing breaks, and else Order. Before
either, the end is refused with Order. After a void end the carry holds a name of zeros, which is the case of Other unless
the setup's name is zeros too. -/
def Stops [varve_keys.Ext] : Prop := ∀ H st id (r : varve_keys.batch.Member) (b : Slice U8), CallsAre H → SetupOk st →
  Log.KeysOk r.carry.keys → 1 ≤ r.me.val → r.me.val ≤ st.n.val →
  (r.carry.sid = st.sid → r.last = some .Reveal ∨ r.last = some .Show → varve_keys.batch.Member.round r st id b ⦃ o =>
    o = (.Err (if (Log.entriesFrom (Rust.nats b.val) 0).isSome then .Order else .Malformed), r) ⦄) ∧
  (r.last ≠ some .Reveal → r.keys = none → varve_keys.batch.Member.finish r st b ⦃ o => o = (.Err .Order, r) ⦄)

/-- The inner call step of a round, before a seed or the root has left, on any delivery that shows no collision. The first round reads nothing. Broken framing gives
Malformed and changes nothing. Where the machine gives none, the code gives TooFew and changes nothing. Where the
machine posts nothing, the code holds its next state and gives Order if this is the round after the member's join, a join of each active party came and the one
in its name holds another key, and
else TooFew. Else the member holds the machine's next state, and gives the bytes of its post, or Signing if ML-DSA gives
no signature. A round gives TooFew and changes nothing if the delivery is early, and else it is this call. So on a timely log a member whose
signing failed at a step before the seed, other than decide, waits until T voids come, which never come after T goes. -/
def Round [varve_keys.Ext] : Prop := ∀ H st γ π id c m t r (b : Slice U8) k, CallsAre H → Ready H st → Fits st π c →
  Admits st γ π c → signer H st π = some k → Log.SigningOk id.signing → Reached H st γ π c m t →
  Holds H st γ π m c t r → m.last ≠ some .reveal → m.last ≠ some .show →
  varve_keys.batch.Member.step r st id b ⦃ o =>
    let b := Rust.nats b.val
    Clashes H st γ π m c t b ∨ Repeats H st γ π m c t b ∨
    if m.last ≠ none ∧ Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
    match next H st γ π m c t b with
    | none => o = (.Err .TooFew, r)
    | some (m', y) => Holds H st γ π m' c (trailTo H st γ π m c t b m') o.2 ∧ match y with
      | none => o.1 = .Err (refusal H st γ π m c t b)
      | some y => Log.outcome octets o.1 = (reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl ⦄ ∧
  varve_keys.batch.Member.round r st id b =
    if Early H st γ π m c (Rust.nats b.val) then .ok (.Err .TooFew, r) else varve_keys.batch.Member.step r st id b

/-- The end of a void batch, on any delivery. The call finish is its inner call blame, unless the member's seed is unshown; then it
gives TooFew and changes nothing, also on broken framing. So on a timely log a member whose seed was never signed waits for good, and keeps its
secrets until it is dropped. The rest holds if the delivery shows no collision. Where the machine waits, the code gives TooFew and holds the state that
has noted the late posts. Else it gives the named and the silent parties, each once, and the carry of the machine's next
batch, which leaves out the named and, on a timely log, the silent. The member keeps no secret but the seed of its signatures' coins. -/
def Void [varve_keys.Ext] : Prop := ∀ H st γ π c m t r (b : Slice U8), CallsAre H → Ready H st → Fits st π c →
  Admits st γ π c → Reached H st γ π c m t → Holds H st γ π m c t r → m.last = some .reveal →
  varve_keys.batch.Member.blame r st b ⦃ o =>
    let b := Rust.nats b.val
    Repeats H st γ π m c t b ∨ Mimics H st γ π m c t b ∨
    if Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
    ∃ m', next H st γ π m c t b = some (m', none) ∧
      if m'.last = some .reveal then o.1 = .Err .TooFew ∧ Holds H st γ π m' c (trailTo H st γ π m c t b m') o.2 else
      ∃ named silent c', o.1 = .Ok (.Void named silent c') ∧
        (∃ y ∈ m'.found, (words named).Perm (numbers y.1) ∧ (words silent).Perm (numbers y.2)) ∧
        start st c' = { m' with found := none } ∧
        c'.run = c.run ∧ c'.keys = c.keys ∧ c'.batch.val = c.batch.val + 1 ∧
        words c'.faulty = addNew (addNew (words c.faulty) (words named)) (if st.plan.timely then words silent else []) ∧
        Fits st π c' ∧ Spent o.2 ∧ o.2.me = r.me ∧ o.2.context = r.context ∧ o.2.active = r.active ⦄ ∧
  varve_keys.batch.Member.finish r st b =
    if Unshown H st γ π m c (Rust.nats b.val) then .ok (.Err .TooFew, r) else varve_keys.batch.Member.blame r st b

/-- The end of a batch with keys, on any delivery. With T posts that name no part, have a signature of 3,309 bytes and
show the root that the member posted, it gives up the machine's keys, with the first T signatures, and these prove the
root. Each abort changes nothing. -/
def Finish [varve_keys.Ext] : Prop := ∀ H st γ π c m t r (b : Slice U8), CallsAre H → Ready H st → c.sid = st.sid → Admits st γ π c →
  Reached H st γ π c m t → Holds H st γ π m c t r → m.last = some .show →
  varve_keys.batch.Member.finish r st b ⦃ o =>
    match Log.posts H.S.toCalls st.n.val st.keys (dig st.sid) 27 π.me (Rust.nats b.val) with
    | none => o = (.Err .Malformed, r)
    | some ps =>
      let root := (planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0)
      let good := ps.filter fun p =>
        p.parts = [] ∧ p.sig.2 - p.sig.1 = 3309 ∧ Log.within (Rust.nats b.val) p.body = Log.bytesOf root
      if good.length < st.t.val then o = (.Err .TooFew, r) else
        ∃ k proof, o = (.Ok (.Keys k proof), { r with keys := none }) ∧ r.keys = some k ∧ KeysAre H st γ m k ∧
          octets proof = ((good.take st.t.val).flatMap fun p => p.sender :: Log.within (Rust.nats b.val) p.sig) ∧
          Session.Proves H.S st 27 root (octets proof) ⦄

/-- The test of a proof, on any bytes, and what a member says of itself. It shows the keys that it holds, which by Holds
are none until it posts their root. It has erased once it has made its last post under the phase's key. -/
def Tells [varve_keys.Ext] : Prop := ∀ H st, CallsAre H → SetupOk st → Log.KeysOk st.keys →
  (∀ x y b, varve_keys.batch.certified st x y b ⦃ z =>
    z = true ↔ Session.Proves H.S st 27 (H.shown (dig x) (dig y)) (Rust.nats b.val) ⦄) ∧
  (∀ r, varve_keys.batch.Member.posted r ⦃ y => y = (r.last, r.context) ⦄) ∧
  (∀ r, varve_keys.batch.Member.impl.keys r ⦃ y => y = r.keys ⦄) ∧
  (∀ r, Spent r → varve_keys.batch.Member.erased r ⦃ y => y = true ⦄) ∧
  ∀ γ π c m t r, Admits st γ π c → (signer H st π).isSome → Reached H st γ π c m t → Holds H st γ π m c t r →
    varve_keys.batch.Member.erased r ⦃ y => y = true ↔ 26 ≤ last st m ⦄

/-! ## What the parameters mean -/

/-- The list of keys and offsets is affine in the points of the values and tails, so lin and const give it. -/
def Affine : Prop := ∀ H st γ a w y ω x, (plan H st γ a w).lin y ω x + (plan H st γ a w).const y ω = keysAt H y ω x

/-- The bytes under the digests of names, runs, parts, dealings, slices, squares and leaves name their values at the places that the code sends, among
values of one shape. -/
def OneToOne : Prop := ∀ st, SetupOk st →
  (∀ X Y : Finset F, X ⊆ committee st → Y ⊆ committee st → setOfPoints X = setOfPoints Y → X = Y) ∧
  (∀ x y : F → Option (List ℕ), (∀ j, ∀ k ∈ x j, k.length = 1568) → (∀ j, ∀ k ∈ y j, k.length = 1568) →
    (present (parties st) x).flatMap (fun z => z.1.val :: z.2) =
      (present (parties st) y).flatMap (fun z => z.1.val :: z.2) →
    ∀ j ∈ parties st, x j = y j) ∧
  (∀ a (x y : Part F (types st)), x.1.length = 1568 → y.1.length = 1568 → (∀ κ, (x.2 κ).isSome = (y.2 κ).isSome) →
    partBytes a (some x) = partBytes a (some y) →
    x.1 = y.1 ∧ ∀ κ, (x.2 κ).map (pointList (len st κ a)) = (y.2 κ).map (pointList (len st κ a))) ∧
  (∀ M i (d e : Dealing F (types st)),
    (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) ++ packF (responses M i d).flatten =
      (parties st).flatMap (fun j => Log.bytesOf (e.1 j)) ++ packF (responses M i e).flatten →
    (∀ j ∈ parties st, d.1 j = e.1 j) ∧ ∀ κ, ∀ x ∈ shownAt st M i κ, d.2 κ x = e.2 κ x) ∧
  (∀ w (x y : Columns st → F), sliceBytes w (some x) = sliceBytes w (some y) → ∀ c, c.val < w → x c = y c) ∧
  (∀ x y : Slot (types st) → F, packF (squaresList x) = packF (squaresList y) → ∀ s, (square st s).isSome → x s = y s) ∧
  ∀ (y y' : Slot (types st) → F) ω ω' l l' r,
    leafBytes (keyAt y ω l r) = leafBytes (keyAt y' ω' l' r) → keyAt y ω l r = keyAt y' ω' l' r

open _root_.Seed.Phase (Kinds Game Low) in
/-- A game whose committee, matrices, orders, layout, forms and decoders are the code's, with at most f exposures and tails shared at degree f, meets the premise Ok of
Seed.Phase.Game.Claim with η = 3329^-36, for some solver and cover. -/
def PlanFits : Prop := ∀ H st γ a v, SetupOk st → ∀ (A : Kinds) (K Root : Type)
  (w : Game F A K (Fin (keys st * 8268 + 36) → F) (Columns st) (Places st) (Fin (keys st * 8268)) (Fin (keys st * 44))
    (Fin (keys st * 205)) Root 36 st.f.val),
  let q := plan H st γ a v
  w.base.committee = q.committee → w.base.T = q.T → w.base.check = q.check → w.base.streamed = q.streamed →
  w.base.place = q.place → w.base.mask = q.mask → w.base.square = q.square → w.base.digit = q.digit →
  w.base.lin = q.lin → w.base.decDigits = q.decDigits → w.base.decCol = q.decCol → w.limit ≤ st.f.val →
  Low st.f.val w.tail → ∃ solve cover, Game.Ok { w with solve := solve, cover := cover } st.n.val
    (max (st.n.val.choose (st.f.val + 2)) ((st.n.val + 1).choose (2 * st.f.val + 2))) (1 / 3329 ^ 36)

/-- An honest post reads back. Let one member make a post, and let another of the same batch hold the same squares. It
reads the bytes (Log.RoundTrip) as the body that the machine made, with its own slice and, if it is another member, its
own part. If no view gets a key, an empty result of the keys reads as a result with no values, so that case is left
out. -/
def ReadsBack : Prop := ∀ H st γ π π' c m t b m' y r a s, Ready H st → Fits st π c → Admits st γ π c →
  Reached H st γ π c m t → next H st γ π m c t b = some (m', some y) → r.out = m'.out →
  (m'.went → r.squares = m'.squares) → (π'.me : F) ∈ activeOf st m' → π'.me ≤ st.n.val → ∀ step ∈ m'.last,
  (step = .gatherKeys → ranks (m'.squares.getD 0) ≠ []) →
  let parts := partsBytes st m' y
  let z := bodyOf H st π' r step π.me ⟨a, parts.map H.S.part, bodyBytes st π m' y.2.1, s, parts[π'.me - 1]?, false⟩
  z.1 = y.2.1 ∧ z.2.2 = y.2.2.2 π'.me ∧ (π'.me ≠ π.me → z.2.1 = y.2.2.1 π'.me)

open _root_.Seed.Phase (catchUp recorded view seedsIn keyPair trueDeal trueSlices) in
/-- Repeats and Mimics are collisions: a head that came now, or that the shown seeds give, and some head of the same sender that came
have one value of H(post; ·), the first under the step's present context and the second under that of the sender's noted post, and they differ in the head or the context. -/
def Collides : Prop := ∀ H st γ π c m t (b : Slice U8), Ready H st → Admits st γ π c → Reached H st γ π c m t →
  let b := Rust.nats b.val
  let q := planOf H st γ m
  let x := inboxOf H st γ π m c t b
  let n := catchUp q m x
  let sd := seedsIn q m (view q m x).1
  let under (s : Step) (d : F → Dig) := [number s, st.n.val] ++ (parties st).flatMap fun r => Log.bytesOf (d r)
  (Repeats H st γ π m c t b →
    ∃ s j h, Came [b] j h ∧ Meets H st m t.read s j (contextOf st (contexts H st γ π m c t b s)) h) ∧
  (m.last = some .reveal → Mimics H st γ π m c t b → ∃ j,
    (∃ s ∈ sd j, Meets H st n (b :: t.read) .join j (nameOf q n) ([17, 0] ++ (keyPair q (tables H st) (nameOf q n) j s).1)) ∨
    (∃ d ∈ trueDeal q (tables H st) n sd j, Meets H st n (b :: t.read) .deal j (runOf q n).1
      (under .deal d.1 ++ packF (responses (runOf q n).2 j d).flatten)) ∨
    Meets H st n (b :: t.read) .spread j (recorded q n)
      (under .spread fun r => H.S.part (sliceBytes (width st) (trueSlices q (tables H st) n sd j r))))

/-- A batch has one plan until T go signatures came, and one after. Its number and the parties left out stay, so parts keep their
lengths. Once these came, the squares stay, and each slice that the member makes or reads is zero outside the columns
of the keys. -/
def OnePlan : Prop := ∀ H st γ π c m t b m' y, Reached H st γ π c m t → next H st γ π m c t b = some (m', y) →
  m'.last ≠ none → m'.batch = m.batch ∧ m'.out = m.out ∧ (m.went → m'.went ∧ m'.squares = m.squares ∧
    let w := keysWidth (m.squares.getD 0)
    (∀ x ∈ y, ∀ j, ∀ z ∈ x.2.2.2 j, ∀ k, w ≤ k.val → z k = 0) ∧
    ∀ j, ∀ x ∈ (inboxOf H st γ π m c t b).1 .spreadKeys j, ∀ z ∈ x.2.2.2, ∀ k, w ≤ k.val → z k = 0)

/-- The carry that a session hands on belongs to the process with the phase's seed of that session. -/
def Handed : Prop := ∀ H st π m c, SetupOk st → Session.Laws H → Session.Reached H st π m → Session.CarryIs H st π m c →
  ∃ tails, Fits st ⟨π.me, Session.phaseSeed H st π, tails⟩ c

/-- All claims on a batch. -/
def Claim : Prop :=
  (∀ [varve_keys.Ext], New ∧ Round ∧ Void ∧ Finish ∧ Stops ∧ Tells ∧ Other) ∧
    ReadsBack ∧ Handed ∧ Affine ∧ OneToOne ∧ PlanFits ∧ Collides ∧ OnePlan

end Refine.Seed.Batch
