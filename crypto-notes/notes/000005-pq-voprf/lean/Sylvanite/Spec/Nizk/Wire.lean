import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Spec.Bridge
import Sylvanite.Spec.Pack
/-!
The byte strings that the proof system hashes (SPEC sections 3.1 and 6-8).
-/
namespace Sylvanite.Nizk
open Hash Fips202

open Classical in
/-- Numbers the elements of a countable type. -/
noncomputable def number {α : Type} (x : α) : ℕ :=
  if h : ∃ f : α → ℕ, Function.Injective f then h.choose x else 0

/-- Encodings of what is hashed. `dom` is the upper half of the INIT tag; the other kinds follow
it. `none` marks values that the code never hashes. -/
structure Wire (St Msg Leaf : Type) where
  dom : ℕ
  /-- The bytes that follow the INIT tag. -/
  st : St → Option (List Byte)
  /-- The words of the message of a round. -/
  msg : ℕ → Msg → Option (List Word)
  leaf : Leaf → List Word

namespace Wire
variable {St Msg Leaf : Type} (w : Wire St Msg Leaf)

structure Inj : Prop where
  dom : w.dom + 63 < 2 ^ 32
  st : ∀ a a' b, w.st a = some b → w.st a' = some b → a = a'
  msg : ∀ i a a' b, w.msg i a = some b → w.msg i a' = some b → a = a'
  leaf : Function.Injective w.leaf

/-- The input of a hash call. -/
def hashStr : HQ St Msg Leaf Digest → Option (List Byte)
  | .init s => (w.st s).map (bytesOfLane (tag w.dom 0) ++ ·)
  | .root h r => some (hashIn (tag (w.dom + 1) 0) (List.ofFn h ++ List.ofFn r))
  | .leaf i v => if i < 2 ^ 32 then some (hashIn (tag (w.dom + 2) i) (w.leaf v)) else none
  | .node i a b =>
    if i < 2 ^ 32 then some (hashIn (tag (w.dom + 3) i) (List.ofFn a ++ List.ofFn b)) else none
  | .absorb i h m =>
    if i < 2 ^ 32 then (w.msg i m).map fun ws => hashIn (tag (w.dom + 4) i) (List.ofFn h ++ ws)
    else none

/-- The input for block `j` of stream `s` of a challenge. A query has stream 0 only. -/
def xofStr (q : XQ Digest) (s : Fin 2) (j : ℕ) : Option (List Byte) :=
  match q with
  | .chal i h =>
    if i < 2 ^ 32 ∧ j < 2 ^ 64 then
      some (streamIn (tag (w.dom + 5) i) h (BitVec.ofNat 64 s) (BitVec.ofNat 64 j)) else none
  | .query h n =>
    if n < 2 ^ 32 ∧ j < 2 ^ 64 ∧ s = 0 then
      some (streamIn (tag (w.dom + 6) 0) h (BitVec.ofNat 64 n) (BitVec.ofNat 64 j)) else none

/-- The blocks that one typed query stands for. -/
abbrev Ix (B : ℕ) : Q St Msg Leaf Digest → Type := SumR (fun _ => Unit) fun _ => Fin 2 × Fin B

def str {B : ℕ} : (Σ q : Q St Msg Leaf Digest, Ix B q) → Option (List Byte)
  | ⟨.inl q, _⟩ => w.hashStr q
  | ⟨.inr q, i⟩ => w.xofStr q i.1 i.2

/-- The string of a block. Blocks that the code never asks for go to the unused kind
`dom + 63`. -/
noncomputable def enc {B : ℕ} (x : Σ q : Q St Msg Leaf Digest, Ix B q) : List Byte :=
  (w.str x).getD (bytesOfLane (tag (w.dom + 63) 0) ++ List.replicate (number x) 0)

/-- The oracle calls as the code makes them, for a block function `O`. -/
noncomputable def oracle (B : ℕ) (O : List Byte → Block) :
    Oracle Id St Msg Leaf Digest (Raw B) where
  hash q := digest (O (w.enc (B := B) ⟨.inl q, ()⟩))
  xof q := fun s j => O (w.enc (B := B) ⟨.inr q, (s, j)⟩)

end Wire

variable {q : ℕ}

def words (v : List ℕ) : List Word := v.map (BitVec.ofNat 64)

/-- `PackF`. -/
def packF (bits : ℕ) (v : List (ZMod q)) : List Word := words (pack bits (v.map ZMod.val))

/-- A matrix, row by row. -/
def rowMajor {α : Type} {a b : ℕ} (M : Fin a → Fin b → α) : List α :=
  List.ofFn fun t : Fin (a * b) => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- The centred entries fit in `zb` bits. -/
def Fits {J : ℕ} (zb : ℕ) (z : Fin J → ZMod q) : Prop :=
  ∀ i, -2 ^ (zb - 1) ≤ (z i).valMinAbs ∧ (z i).valMinAbs < 2 ^ (zb - 1)

instance {J : ℕ} (zb : ℕ) (z : Fin J → ZMod q) : Decidable (Fits zb z) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- `Pack_zb(z + 2^(zb-1))`. -/
def packZ {J : ℕ} (zb : ℕ) (z : Fin J → ZMod q) : List Word :=
  words (pack zb (List.ofFn fun i => ((z i).valMinAbs + 2 ^ (zb - 1)).toNat))

/-- The message of round 1. -/
def encZ {J₀ J₁ : ℕ} (zb₀ zb₁ : ℕ) (z : Fin (J₀ + J₁) → ZMod q) : Option (List Word) :=
  if Fits zb₀ (fun i => z (Fin.castAdd _ i)) ∧ Fits zb₁ (fun i => z (Fin.natAdd _ i)) then
    some (packZ zb₀ (fun i => z (Fin.castAdd _ i)) ++ packZ zb₁ fun i => z (Fin.natAdd _ i))
  else none

/-- A leaf: the rows in the order `ix`, then the masks. -/
def encLeaf (bits : ℕ) {ι : Type} {n η : ℕ} (ix : ι ≃ Fin n) (v : Leaf (ZMod q) ι η) : List Word :=
  packF bits (List.ofFn (fun i => v.1 (ix.symm i)) ++ List.ofFn v.2)

variable [Fact q.Prime]

/-- The messages of tail A. -/
noncomputable def TailA.encMsg {K : Type} [Field K] [Algebra (ZMod q) K] {e d η J₀ J₁ : ℕ}
    (basis : Module.Basis (Fin e) (ZMod q) K) (bits μ zb₀ zb₁ i : ℕ) :
    TailA.Msg (ZMod q) K d η (J₀ + J₁) → Option (List Word)
  | .c C => if i = 0 then some (packF bits (rowMajor C)) else none
  | .z z => if i = 1 then encZ zb₀ zb₁ z else none
  | .s s => if 2 ≤ i ∧ i < 2 + μ then
      some (packF bits (List.ofFn (basis.repr s.1) ++ List.ofFn (basis.repr s.2))) else none
  | .v V => if i = 2 + μ then some (packF bits (rowMajor fun t j => basis.repr (V j) t)) else none

/-- The messages of tail B. -/
def TailB.encMsg {d η J₀ J₁ ρ dq : ℕ} (bits zb₀ zb₁ i : ℕ) :
    TailB.Msg (ZMod q) d η (J₀ + J₁) ρ dq → Option (List Word)
  | .c C => if i = 0 then some (packF bits (rowMajor C)) else none
  | .z z => if i = 1 then encZ zb₀ zb₁ z else none
  | .q Qm => if i = 2 then some (packF bits (rowMajor Qm)) else none

noncomputable def TailA.wire {St K : Type} [Field K] [Algebra (ZMod q) K] {m e d η J₀ J₁ : ℕ}
    (dom : ℕ) (st : St → Option (List Byte)) (basis : Module.Basis (Fin e) (ZMod q) K)
    (bits μ zb₀ zb₁ : ℕ) :
    Wire St (TailA.Msg (ZMod q) K d η (J₀ + J₁)) (Leaf (ZMod q) (TailA.Row m e) η) :=
  ⟨dom, st, TailA.encMsg basis bits μ zb₀ zb₁, encLeaf bits (TailA.rowIx m e)⟩

def TailB.wire {St : Type} {m d η J₀ J₁ ρ nb dq : ℕ} (dom : ℕ) (st : St → Option (List Byte))
    (bits zb₀ zb₁ : ℕ) :
    Wire St (TailB.Msg (ZMod q) d η (J₀ + J₁) ρ dq) (Leaf (ZMod q) (TailB.Row m ρ nb) η) :=
  ⟨dom, st, TailB.encMsg bits zb₀ zb₁, encLeaf bits (TailB.rowIx m ρ nb)⟩

/-! ### Proofs as words -/

/-- Reads a value from the front of a word string and returns the rest. -/
abbrev Parser (α : Type) := List Word → Option (α × List Word)

/-- One section of `n` values of `bits` bits, each below `bound`. -/
def section_ (bits n bound : ℕ) : Parser (List ℕ) := fun ws =>
  (unpack bits n bound ((ws.take (packedWords bits n)).map BitVec.toNat)).map
    (·, ws.drop (packedWords bits n))

/-- `UnpackF`. -/
def secF (q bits n : ℕ) : Parser (Fin n → ZMod q) := fun ws =>
  (section_ bits n q ws).map fun o => (Sampler.toVec q n o.1, o.2)

def secZ (q zb J : ℕ) : Parser (Fin J → ZMod q) := fun ws =>
  (section_ zb J (2 ^ zb) ws).map fun o =>
    (fun i => (((o.1.getD i 0 : ℕ) : ℤ) - 2 ^ (zb - 1) : ℤ), o.2)

def decZ (q : ℕ) {J₀ J₁ : ℕ} (zb₀ zb₁ : ℕ) : Parser (Fin (J₀ + J₁) → ZMod q) := fun ws =>
  (secZ q zb₀ J₀ ws).bind fun o => (secZ q zb₁ J₁ o.2).map fun o' => (Fin.append o.1 o'.1, o'.2)

/-- A section that holds a matrix row by row. -/
def secM (q bits a b : ℕ) : Parser (Fin a → Fin b → ZMod q) := fun ws =>
  (secF q bits (a * b) ws).map fun o => (fun i j => o.1 (finProdFinEquiv (i, j)), o.2)

noncomputable def TailA.decMsg {K : Type} [Field K] [Algebra (ZMod q) K] {e d η J₀ J₁ : ℕ}
    (basis : Module.Basis (Fin e) (ZMod q) K) (bits μ zb₀ zb₁ i : ℕ) :
    Parser (TailA.Msg (ZMod q) K d η (J₀ + J₁)) := fun ws =>
  if i = 0 then (secM q bits η (d + 1) ws).map fun o => (.c o.1, o.2)
  else if i = 1 then (decZ q zb₀ zb₁ ws).map fun o => (.z o.1, o.2)
  else if i < 2 + μ then (secF q bits (e + e) ws).map fun o =>
    (.s (basis.equivFun.symm fun t => o.1 (Fin.castAdd _ t),
      basis.equivFun.symm fun t => o.1 (Fin.natAdd _ t)), o.2)
  else if i = 2 + μ then (secM q bits e (d + 1) ws).map fun o =>
    (.v fun j => basis.equivFun.symm (o.1 · j), o.2)
  else none

def TailB.decMsg {d η J₀ J₁ ρ dq : ℕ} (bits zb₀ zb₁ i : ℕ) :
    Parser (TailB.Msg (ZMod q) d η (J₀ + J₁) ρ dq) := fun ws =>
  if i = 0 then (secM q bits η (d + 1) ws).map fun o => (.c o.1, o.2)
  else if i = 1 then (decZ q zb₀ zb₁ ws).map fun o => (.z o.1, o.2)
  else if i = 2 then (secM q bits ρ (dq + 1) ws).map fun o => (.q o.1, o.2)
  else none

/-- The opened columns, position by position. -/
def encParts (bits : ℕ) {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) (ps : List (ι → ZMod q)) : List Word :=
  packF bits (ps.flatMap fun p => List.ofFn fun i => p (ix.symm i))

def decParts (bits l : ℕ) {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) : Parser (List (ι → ZMod q)) :=
  fun ws => (secM q bits l n ws).map fun o => (List.ofFn fun i r => o.1 i (ix r), o.2)

/-- The layout of a proof with `n` messages. -/
structure Codec (St Msg Leaf Part : Type) extends Wire St Msg Leaf where
  n : ℕ
  decMsg : ℕ → Parser Msg
  encParts : List Part → List Word
  decParts : Parser (List Part)

namespace Codec
variable {St Wit Coins Msg Leaf Part : Type} (c : Codec St Msg Leaf Part)

/-- The messages of rounds `i, i + 1, …`. -/
def encMsgs : ℕ → List Msg → List Word
  | _, [] => []
  | i, m :: ms => (c.msg i m).getD [] ++ encMsgs (i + 1) ms

/-- `r` messages from round `i` on. -/
def decMsgs : ℕ → ℕ → Parser (List Msg)
  | _, 0, ws => some ([], ws)
  | i, r + 1, ws =>
    (c.decMsg i ws).bind fun o => (decMsgs (i + 1) r o.2).map fun o' => (o.1 :: o'.1, o'.2)

def encProof (π : Proof Msg Part Digest) : List Word :=
  List.ofFn π.rt ++ (c.encMsgs 0 π.msgs ++ BitVec.ofNat 64 π.nonce ::
    (c.encParts π.parts ++ π.sibs.flatMap List.ofFn))

def decProof (ws : List Word) : Option (Proof Msg Part Digest) :=
  if ws.length < num(digestWords) then none else
  (c.decMsgs 0 c.n (ws.drop num(digestWords))).bind fun o =>
    match o.2 with
    | [] => none
    | nonce :: rest =>
      if 2 ^ 32 ≤ nonce.toNat then none else
      (c.decParts rest).bind fun p =>
        if p.2.length % num(digestWords) = 0 then
          some ⟨fun i => ws.getD i 0, o.1, nonce.toNat, p.1, digests p.2⟩
        else none

open Classical in
/-- The encoding of a well-formed proof. Any other proof gets a string that does not parse and is
too long for memory. -/
noncomputable def words (π : Proof Msg Part Digest) : List Word :=
  if c.decProof (c.encProof π) = some π then c.encProof π
  else List.replicate (2 ^ 64 + number π) (BitVec.allOnes 64)

variable {B : ℕ} (P : Iop St Wit Coins Msg Part Leaf (Raw B)) (O : List Byte → Block)

/-- The verifier on words. -/
noncomputable def verify (st : St) (ws : List Word) : Bool :=
  match c.decProof ws with
  | none => false
  | some π => P.verify (m := Id) (c.oracle B O) st π

/-- The prover on words. -/
noncomputable def prove (st : St) (w : Wit) (coins : Coins) : Option (List Word) :=
  Option.map c.encProof (P.prove (m := Id) (c.oracle B O) st w coins)

end Codec

noncomputable def TailA.codec {St K : Type} [Field K] [Algebra (ZMod q) K] {m e d η J₀ J₁ : ℕ}
    (dom : ℕ) (st : St → Option (List Byte)) (basis : Module.Basis (Fin e) (ZMod q) K)
    (bits μ l zb₀ zb₁ : ℕ) : Codec St (TailA.Msg (ZMod q) K d η (J₀ + J₁))
      (Leaf (ZMod q) (TailA.Row m e) η) (Fin m ⊕ Fin e → ZMod q) where
  toWire := TailA.wire dom st basis bits μ zb₀ zb₁
  n := μ + 3
  decMsg := TailA.decMsg basis bits μ zb₀ zb₁
  encParts := encParts bits finSumFinEquiv
  decParts := decParts bits l finSumFinEquiv

def TailB.codec {St : Type} {m d η J₀ J₁ ρ nb dq : ℕ} (dom : ℕ) (st : St → Option (List Byte))
    (bits l zb₀ zb₁ : ℕ) : Codec St (TailB.Msg (ZMod q) d η (J₀ + J₁) ρ dq)
      (Leaf (ZMod q) (TailB.Row m ρ nb) η) (Fin m ⊕ Fin ρ × Fin nb → ZMod q) where
  toWire := TailB.wire dom st bits zb₀ zb₁
  n := 3
  decMsg := TailB.decMsg bits zb₀ zb₁
  encParts := encParts bits (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv)
  decParts := decParts bits l (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv)

end Sylvanite.Nizk
