import Selection.Spec.Scheme
import Selection.Spec.Seeds.Ideal
import Selection.Spec.Sdith.Constraints
/-!
# SDitH 3.0: functions, keys, the tree and the challenge

Nodes are numbered as in a heap: the root is 1, node `v` has the children `2v` and `2v + 1`, and leaf `i` of repetition `e`
is node `L + iτ + e`, where `L = τN`.
-/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind

abbrev Block := BitVec 128

/-- The hash functions other than `Hash_piop`: one for each prefix of SHAKE, and one for each use without a prefix. -/
inductive Tag where
  | bavc | aux | lines | matrix | gamma | indices | keys | cipherIndices
  deriving DecidableEq

def Tag.len (P : Params) : Tag → Nat
  | bavc | aux | lines => 256
  | matrix => 144 * 1000
  | gamma => 7680
  | keys => 512
  | indices | cipherIndices => P.tau * P.kappa + P.wPow

/-- The cipher, its inverse, which the scheme does not call, and the hash functions. -/
inductive Call where
  | enc (k p : Block)
  | dec (k c : Block)
  | hash (t : Tag) (x : Bits)

abbrev O (P : Params) : Sig := ⟨Call, fun | .enc .. => Block | .dec .. => Block | .hash t _ => BitVec (t.len P)⟩

variable {P : Params} {S : Sig} {α β : Type}

def enc (k p : Block) : Prog (O P) Block := ask (S := O P) (.enc k p)
def hash (t : Tag) (x : Bits) : Prog (O P) (BitVec (t.len P)) := ask (S := O P) (.hash t x)
def word (n : Nat) : Prog S (Word n) := do pure ⟨← bits n⟩

/-- Run `f` on each element and append the results to `done`. -/
def each (f : α → Prog S β) : List α → (done : Array β := #[]) → Prog S (Array β)
  | [], done => pure done
  | a :: l, done => do each f l (done.push (← f a))

def encAll {m : Nat} (k : Block) (xs : Blocks 128 m) : Prog (O P) (Blocks 128 m) := do
  let ys ← each (enc k) xs.toList
  pure (.ofFn fun b => ys.getD b 0)

/-! ## Keys -/

structure PK where
  seed : Block
  y : Word 432

def PK.bits (pk : PK) : Bits := toBits pk.seed ++ toBits pk.y.val

/-- The columns of `H'`, each cut from four blocks of the counter mode. -/
@[irreducible] def matrix (seed : Block) : Prog (O P) (Array (Word 432)) :=
  each (fun j => do
    let b ← encAll seed (.ofFn fun t : Fin 4 => .ofNat 128 (4 * j + t))
    pure ⟨(b[3] ++ b[2] ++ b[1] ++ b[0]).setWidth 432⟩) (List.range 9928)

/-- The 32-bit words below the last multiple of 185, from the last `left` of the first `2 ^ 26` blocks of the counter mode,
until there are 56. The statement `EnoughWords` says that a permutation gives them. -/
def acceptedWords (seed : Block) : (left : Nat) → (found : List Nat) → Prog (O P) (List Nat)
  | 0, found => pure found
  | left + 1, found =>
    if 56 ≤ found.length then pure found else do
      let b ← enc seed (.ofNat 128 (2 ^ 26 - 1 - left))
      acceptedWords seed left
        (found ++ ((List.range 4).map fun t => (b.extractLsb' (32 * t) 32).toNat).filter (· < 185 * 23216039))

/-- The witness, in five elements of `K`. -/
def witness (w : Vector K 5) : Word 616 :=
  ⟨(w[4].val ++ w[3].val ++ w[2].val ++ w[1].val ++ w[0].val).setWidth 616⟩

def keyPair (seed : Block) (pos : Nat → Nat) : Prog (O P) (PK × Vector K 5) := do
  pure (⟨seed, syndrome (← matrix seed) pos⟩, .ofFn fun j => (encodeWitness pos).part (128 * j) 128)

def gen : Prog (O P) (PK × Vector K 5) := do
  let seed ← bits 128
  let words ← acceptedWords (← bits 128) (2 ^ 26) []
  keyPair seed fun c => words.getD c 0 % 185

/-! ## Labels (Algorithms 5 and 6) -/

def label (P : Params) (salt : Block) (family : Bool) (tweak : Nat) : Block :=
  if P.cipher then 0#1 ++ BitVec.ofBool family ++ salt.extractLsb' 24 102 ++ BitVec.ofNat 24 tweak
  else BitVec.ofBool family ++ salt.extractLsb' 24 103 ++ BitVec.ofNat 24 tweak

def nodeLabels (P : Params) : Labels 128 128 2 := fun salt v => .ofFn fun b => label P salt true (2 * v + b)

/-- Two labels for the commitment and nine for the stream. -/
def leafLabels (P : Params) : Labels 128 128 11 := fun salt v => .ofFn fun b =>
  if b < 2 then label P salt true (2 * v + b) else label P salt false (2 ^ 16 * ((v - P.leaves) % P.tau) + (b - 2))

def children : Keyed (O P) 128 128 2 := fun k salt v => encAll k (nodeLabels P salt v)
def leafValues : Keyed (O P) 128 128 11 := fun k salt v => encAll k (leafLabels P salt v)

/-! ## The tree -/

/-- Node `v` with the value `k`, and all nodes below it. -/
def below (salt : Block) (v : Nat) (k : Block) : Prog (O P) (List (Nat × Block)) :=
  if 0 < v ∧ v < P.leaves then do
    let c ← children k salt v
    pure ((v, k) :: ((← below salt (2 * v) c[0]) ++ (← below salt (2 * v + 1) c[1])))
  else pure [(v, k)]
termination_by P.leaves - v

/-- Commitment and stream of each leaf; entry `j` is for node `L + j`. -/
abbrev Leaves (P : Params) := Vector (Blocks 128 11) P.leaves

/-- Enter the nodes of `z` and all nodes below them. -/
def nodesBelow (salt : Block) (z : List (Nat × Block)) (nodes : Array Block := .replicate (2 * P.leaves) 0) :
    Prog (O P) (Array Block) := do
  let known ← each (fun (v, k) => below salt v k) z
  pure (known.toList.flatten.foldl (fun a (v, k) => a.setIfInBounds v k) nodes)

/-- The values of the nodes below those of `o.z`, and the leaves, which are taken from `o.outs` if listed there. -/
def expand (salt : Block) (o : Opening 128 11) : Prog (O P) (Array Block × Leaves P) := do
  let nodes ← nodesBelow salt o.z
  let leaves ← each (fun v => (o.outs.lookup v).elim (leafValues (nodes.getD v 0) salt v) pure)
    (List.range' P.leaves P.leaves)
  pure (nodes, .ofFn fun j => leaves.getD j default)

/-- `i*`, as `τ` fields of `log₂ N` bits. -/
structure Indices (P : Params) where
  val : BitVec (P.tau * P.kappa)
  ne_zero : val ≠ 0

def Indices.get (i : Indices P) (e : Nat) : Nat := (i.val.extractLsb' (e * P.kappa) P.kappa).toNat

/-- The hidden leaves, by repetition. -/
def Indices.leaves (i : Indices P) : List Nat := (List.range P.tau).map fun e => P.leaves + i.get e * P.tau + e

def hiddenBelow (L : Nat) (hidden : Nat → Bool) (v : Nat) : Paths :=
  if !hidden v then .opened v
  else if 0 < v ∧ v < L then .node v (hiddenBelow L hidden (2 * v)) (hiddenBelow L hidden (2 * v + 1))
  else .leaf v
termination_by L - v

/-- A node is hidden if it is a hidden leaf or an ancestor of one. -/
def Indices.paths (i : Indices P) : Paths :=
  let leaves := i.leaves
  hiddenBelow P.leaves (fun v => leaves.any fun u => u >>> (u.log2 - v.log2) == v) 1

def Indices.cover (i : Indices P) : List Nat := i.paths.cover

/-! ## The challenge -/

def admissible (x : BitVec (P.tau * P.kappa)) : Option (Indices P) :=
  if h : x ≠ 0 then
    let i : Indices P := ⟨x, h⟩
    if i.cover.length ≤ P.tOpen then some i else none
  else none

def challengeAt (row : BitVec 256) (ctr : BitVec 32) : Prog (O P) (Option (Indices P)) :=
  if P.cipher then do
    let y ← hash .keys (toBits row)
    let c₀ ← enc (y.extractLsb' 257 127 ++ 0#1) (1#1 ++ y.extractLsb' 32 95 ++ ctr)
    let c₁ ← enc (y.extractLsb' 385 127 ++ 1#1) (1#1 ++ y.extractLsb' 160 95 ++ ctr)
    if (c₀ ^^^ c₁).extractLsb' 0 (P.wPow - 1) = 0 then
      let x ← hash .cipherIndices (toBits row ++ toBits ctr ++ toBits c₀ ++ toBits c₁)
      pure (admissible (x.setWidth _))
    else pure none
  else do
    let x ← hash .indices (toBits row ++ toBits ctr)
    pure (if x.extractLsb' (P.tau * P.kappa) P.wPow = 0 then admissible (x.setWidth _) else none)

/-- The first admissible one among the last `left` of the `2 ^ 32` counters. -/
def search (row : BitVec 256) : (left : Nat) → Prog (O P) (Option (BitVec 32 × Indices P))
  | 0 => pure none
  | left + 1 => do
    let ctr := BitVec.ofNat 32 (2 ^ 32 - 1 - left)
    match ← challengeAt row ctr with
    | some i => pure (some (ctr, i))
    | none => search row left

def sampleChallenge (row : BitVec 256) : Prog (O P) (Option (BitVec 32 × Indices P)) := search row (2 ^ 32)

end Selection.Sdith
