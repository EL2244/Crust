import Refine.MoulinUnaided.Statement.Prep
import Refine.MoulinUnaided.Statement.Load
/-! # Committees, tasks, stored shares, pair keys and dealing on bytes

Sections 2, 3.2 and 6 and the appendix of specs/moulin-unaided.md. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical Finset
variable (O : Calls)

/-! ## Committees and tasks -/
/-- A committee is its bytes: T, N, the key set, N keys, the label and the order number. -/
structure Com where (bytes : Bytes)
namespace Com
variable (c : Com)
def T : ℕ := (c.bytes.getD 0 0).val
def N : ℕ := (c.bytes.getD 1 0).val
def set : ℕ := (c.bytes.getD 2 0).val
def key (i : ℕ) : Bytes := (c.bytes.drop (3 + 1568 * (i - 1))).take 1568
def order : Bytes := (c.bytes.drop (3 + 1568 * c.N + 32)).take 8
def hash : Bytes := O.digest "committee" [c.bytes]
def indices : List ℕ := List.range' 1 c.N
/-- The key set has parameters of key sessions for n signers. The sets 5 and 6 are those of keys for blocks. -/
def Serves (n : ℕ) : Prop := c.set = 1 ∧ n ≤ 32 ∨ c.set = 5 ∧ n ≤ 40 ∨ c.set ∈ [0, 2, 3, 6] ∧ n ≤ 128
def Valid : Prop := c.bytes.length = 3 + 1568 * c.N + 40 ∧ 2 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 128 ∧ c.Serves c.T ∧ (c.indices.map c.key).Nodup
/-- C1: the place of a listed key. -/
def place (pub : Bytes) : Except Abort ℕ :=
  if pub ∈ c.indices.map c.key then .ok ((c.indices.map c.key).idxOf pub) else .error .Task
def Quorum (S : List ℕ) : Prop := c.T ≤ S.length ∧ S.IsChain (· < ·) ∧ ∀ i ∈ S, 1 ≤ i ∧ i ≤ c.N
def Follows (old : Com) : Prop := Nat.ofDigits 256 (old.order.map Fin.val) < Nat.ofDigits 256 (c.order.map Fin.val) ∧
  ∀ i ∈ old.indices, old.key i ∉ c.indices.map c.key
/-- The committee of the model, whose parties are the indices. -/
def model : Threshold.Committee τ := ⟨c.T, c.indices.toFinset, default⟩
end Com
def sizeFor (n : ℕ) : Size := if n ≤ 40 then .small else .large
structure Job where (kind attempts : ℕ) (committee : Bytes) (signers : List ℕ) (title : Bytes) (more : List Bytes)
namespace Job
variable (j : Job)
def parts : List Bytes := [ascii "moulin-u", le 1 j.kind, le 1 j.attempts, j.committee,
  le 1 j.signers.length ++ j.signers.flatMap (le 2), j.title] ++ j.more
def Formed : Prop := j.attempts < 256 ∧ j.committee.length = 64 ∧ j.signers.length < 256 ∧ j.signers.IsChain (· < ·) ∧
  (∀ i ∈ j.signers, i < 256) ∧ (j.kind = 1 ∧ j.title = [] ∧ j.more = [] ∨ j.title.length = 64 ∧
    (j.kind = 2 ∧ j.more = [] ∨ j.kind = 3 ∧ j.more.map List.length = [64, 64]))
/-- C1: the task that the bytes y write. -/
def admit (y : Bytes) : Except Abort Job := if h : ∃ j : Job, j.Formed ∧ encode j.parts = y then .ok h.choose else .error .Task
def place (i : ℕ) : Except Abort ℕ := if i ∈ j.signers then .ok (j.signers.idxOf i) else .error .Task
/-- The channel before round 0, with n new parties. -/
def channel (n place : ℕ) (key : ℕ → Bytes) (party : Bool) (crs : Option Bytes) : Chan :=
  ⟨⟨j.kind = 3, j.signers, n⟩, place, key, List.replicate 64 0, List.replicate 64 0, party, some j.parts, 0, crs⟩
end Job

/-! ## Keys and shares -/
/-- An identity: its ML-KEM seed, its coin secret and its public key. -/
structure Identity where (kem hk pub : Bytes)
/-- The public part of a sharing, with the matrix that ρ expands to. -/
structure Group where (committee title : Bytes) (rho : Rho) (A : Mat) (t : Vec 6 Fq) (seed : Bytes)
namespace Group
variable (g : Group)
def pk : PK := ⟨g.rho, g.A, high g.t⟩
def tBytes : Bytes := packMod (List.ofFn g.t)
def image : Bytes := O.digest "image" [packMod (List.ofFn (g.A.app fun i => g.t (i.castLE (by norm_num))))]
def keyHash : Bytes := O.digest "key" [List.ofFn g.rho, g.tBytes, g.image O]
def keyFile (order : Bytes) : Bytes := 255 :: O.digest "holds" [g.committee, order, g.title, List.ofFn g.rho, g.tBytes]
def write : Bytes := encode [ascii "moulin-u", g.committee, g.title, List.ofFn g.rho, g.tBytes, g.image O, g.seed]
def Formed : Prop := g.committee.length = 64 ∧ g.title.length = 64 ∧ g.seed.length = 64
end Group
structure Share where (group : Group) (com : Com) (index : ℕ) (sh : Auth) (sq : Vec 5 Fq) (keys : Bytes)
namespace Share
variable (s : Share)
def write : Bytes :=
  let body := encode [s.group.write O, s.com.bytes, le 1 s.index, packMod (List.ofFn (authValues s.sh)), packMod (List.ofFn s.sq), s.keys]
  body ++ O.digest "stored" [body]
def Formed : Prop := s.group.Formed ∧ s.com.Valid ∧ s.group.committee = s.com.hash O ∧ 1 ≤ s.index ∧ s.index ≤ s.com.N ∧
  s.keys.length = 32 * s.com.N
/-- The stored keys by the places of the signers S, and zeros for other places. -/
def keyFor (S : List ℕ) (j : ℕ) : Bytes :=
  if j < S.length then (s.keys.drop (32 * (S.getD j 0 - 1))).take 32 else List.replicate 32 0
end Share

/-! ## Pair keys -/
/-- ML-KEM: encapsulation to a key on 32 bytes, and decapsulation under a seed. -/
structure Kem where (pub : Bytes → Bytes) (enc : Bytes → Bytes → Option (Bytes × Bytes)) (dec : Bytes → Bytes → Option Bytes)
def Identity.new (K : Kem) (seed : Bytes) : Identity :=
  let y := (O.g (purpose "identity") [seed]).first 128; ⟨y.take 64, y.drop 64, K.pub (y.take 64)⟩
/-- The places with which place j makes a key. -/
def Parties.keyed (ps : Parties) (j : ℕ) : List ℕ := (ps.others .all j).filter fun k => ¬ ps.reshare ∨ ps.IsNew j ∨ ps.IsNew k
def Parties.index (ps : Parties) (j : ℕ) : ℕ := if ps.IsNew j then j - ps.signers.length + 1 else ps.signers.getD j 0
variable (K : Kem) (ch : Chan) (c : Coins)
/-- C8: one encapsulation to each of these places. -/
def encapsulate (old new : Com) : Except Abort (List (Bytes × Bytes)) :=
  (ch.parties.keyed ch.place).mapM fun j =>
    let i := ch.parties.index j; let n := if ch.parties.IsNew j then 128 + i else i
    match (c.stream O .early "kem" n []).toOption.bind fun s =>
      K.enc ((if ch.parties.IsNew j then new else old).key i) (s.first 32) with
    | some x => .ok x | none => .error .KemKey
/-- The pair keys, from both encapsulations of each pair, under the context ctx. -/
def setKeys (seed ctx : Bytes) (mine : List (Bytes × Bytes)) (got : Bytes) : Except Abort Chan := do
  let keys ← ((ch.parties.keyed ch.place).zip (mine.zip (cut (mine.map fun _ => 1568) got))).mapM fun (j, x, y) =>
    match K.dec seed y with
    | none => .error .KemKey
    | some z =>
      let cts := if j < ch.place then [y, x.1] else [x.1, y]; let me := ch.parties.number ch.place; let it := ch.parties.number j
      pure (j, xor ((O.prf x.2 (purpose "pair") ([me, it, ctx] ++ cts)).first 32) ((O.prf z (purpose "pair") ([it, me, ctx] ++ cts)).first 32))
  pure { ch with key := fun j => (keys.lookup j).getD (ch.key j) }
/-- The keys that a share keeps, one for each party of a group, with zeros at its own place. -/
def storedKeys (group : Side) : Bytes := (ch.parties.places group).flatMap fun j =>
  if j = ch.place then List.replicate 32 0 else (ch.shared O "stored" [ch.sid] j).first 32

/-! ## Dealing -/
/-- A draw of n values, and the stream after its last word. -/
def uniform (m n : ℕ) (s : Stream) : Except Abort ((Fin n → ZMod m) × Stream) := match draw m n s with
  | some x => .ok (x, fun i => s ((bitsOf m + 7) / 8 * sInf {k | n ≤ (kept m k s).length} + i))
  | none => .error .Draw
/-- The points 1 to n of polynomials of degree below t with the values x at 0. The highest coefficients come first. -/
def shareOut {m w : ℕ} (x : Fin w → ZMod m) (t n : ℕ) (s : Stream) : Except Abort (ℕ → Fin w → ZMod m) := do
  let (p, _) ← (List.range (t - 1)).foldlM (fun (p, s) _ => do
    let (ψ, s) ← uniform m w s
    pure (fun j => ((j + 1 : ℕ) : ZMod m) • (p j + ψ), s)) ((fun _ => 0 : ℕ → Fin w → ZMod m), s)
  pure fun j => if j < n then p j + x else 0
/-- A party's points: 5,895 values and six masks modulo P, 1,280 values and 21 masks modulo q. -/
abbrev Points := (Fin 5901 → Fp) × (Fin 1301 → Fq)
/-- The wide masks of share conversion, under the key that the stream f gives. -/
def wideMasks (f : Stream) (i : Fin 1301) : ℤ :=
  wideDraw (13, 0) (fun j => O.g (purpose "draw") [f.first 64, ascii "wide", le 2 j]) i
/-- The pads of the session's one encryption from place i to place j. -/
def veils (i j : ℕ) : Except Abort Points := do
  let (x, s) ← uniform P 5901 (O.prf (ch.key (if i = ch.place then j else i)) (purpose "encrypt")
    [ch.sid, ch.parties.number i, ch.parties.number j])
  pure (x, (← uniform q 1301 s).1)
/-- The encrypted points for each other receiver, and this party's own. -/
def dealOut (dst : Side) (com : Com) (masks : Fin 5901 → Fp) (wide : Fin 1301 → ℤ) : Except Abort (Bytes × Points) := do
  let p ← shareOut masks com.T com.N (← c.stream O .early "deal" 0 [])
  let r ← shareOut (fun i => (wide i : Fq)) com.T com.N (← c.stream O .early "deal" 1 [])
  let first := (ch.parties.places dst).headD 0
  let y ← (ch.parties.others dst ch.place).mapM fun j => do
    let v ← veils O ch ch.place j
    pure (packMod (List.ofFn (v.1 + p (j - first))) ++ packMod (List.ofFn (v.2 + r (j - first))))
  pure (y.flatten, if ch.place ∈ ch.parties.places dst then (p (ch.place - first), r (ch.place - first)) else 0)
/-- Adds the points that the other signers dealt, from the private part y. -/
def addDealt (x : Points) (y : Bytes) : Except Abort Points := do
  let others := ch.parties.others .signers ch.place
  let l ← (others.zip (cut (others.map fun _ => 32456 + 3741) y)).mapM fun (j, e) => do
    let v ← veils O ch j ch.place
    let y : Points := (fun i => (readMod P (e.take 32456)).getD i 0, fun i => (readMod q (e.drop 32456)).getD i 0)
    pure (y - v)
  pure (x + l.sum)
/-- The weights of the test on dealt shares, from toss 4, and a party's six test values. -/
def dealWeights (t : Coin) : Except Abort (List (Fin 5895 → Fp)) := (List.range' 1 6).mapM fun l => (·.1) <$> uniform P 5895 (t.stream O l 0)
def testValues (t : Coin) (x : Points) : Except Abort Bytes := do
  pure (packMod ((← dealWeights O t).zipIdx.map fun (g, l) =>
    x.1 (.ofNat _ (5895 + l)) + ∑ i : Fin 5895, g i * x.1 (i.castLE (by norm_num))))
/-- The values modulo m that field i lists, entry by entry. -/
def Landed.listed (l : Landed) (m i : ℕ) : List (ZMod m) :=
  ((l.fields[i]?.map fun f => l.parties.places f.src).getD []).flatMap fun j => readMod m (l.entry i j)
def dealFields (dst : Side) (n : ℕ) : List Field := [toAll 6, plain .listed [.mod P 6] dst .all, .values n]
def testRound (x : List Fp) (dst : Side) (listed : Bytes) : Round :=
  ⟨dealFields dst (x.length - 6), [packMod (x.take 6), listed, packMod (x.drop 6)]⟩
/-- C9: the six sums and the listed values lie on polynomials of degree below T. -/
def testDegree (l : Landed) (T : ℕ) : Except Abort Unit :=
  let y := l.values P 0 ++ l.listed P 1
  check .DegreeModP (∀ k < 6, ∃ f : Polynomial Fp, f.degree < T ∧ ∀ i < y.length / 6, f.eval (i : Fp) = y.getD (6 * i + k) 0)
end Refine.MoulinUnaided.Wire
