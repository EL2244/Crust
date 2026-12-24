import Selection.Spec.Scheme
import Selection.Spec.MqomOne.Routines
/-! # MQOM 3.0 with one tree: the parts of a selection signature -/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Params}

structure Pub (P : Params) where
  pk : PK P
  salt : K
  coms : Vector (Tree (K × K) P.ell) P.tau
  aux : Vector (K × K) P.tau
  com₁ : Vector (BitVec 256) P.tau
  /-- `(α₀, α₁)` of all repetitions but the last two -/
  alphas : Vector (K × K) (P.tau - 2)

/-- `(α₀, α₁)` of repetition `e`. -/
def answer (lines : Vector (Line P) P.tau) (e : Nat) : K × K := lines[e]?.elim (0, 0) fun l => (l.α₀, l.α₁)

/-- `(pub, a)` -/
def assemble (pk : PK P) (salt : K) (lines : Vector (Line P) P.tau) : Pub P × Vector K 4 :=
  let (s, t) := (answer lines (P.tau - 2), answer lines (P.tau - 1))
  (⟨pk, salt, lines.map (·.coms), lines.map (·.aux), lines.map (·.com₁), .ofFn fun e => answer lines e⟩,
    #v[s.1, s.2, t.1, t.2])

/-! ## The table: the root and all first children -/

def table (tree : Heap K (shape P)) : Vector K (leafCount P) :=
  let entries := (tree.sum :: tree.firsts).toArray
  .ofFn fun c => entries.getD c 0

def rows (i : Indices P) : List (Vector K (leafCount P)) := ((mask i).summands [0] 1).map fun entries =>
  .ofFn fun c => (entries.map fun k => if c.val = k then 1 else 0).sum

/-! ## Presigning -/

/-- The signer's steps after the expansion of the tree and the leaves. -/
def finish (pk : PK P) (w : Vector K 2) (salt : K) (tree : Heap K (shape P))
    (leaves : Vector (Tree Leaf P.ell) P.tau) : Prog (O P) (Pub P × Vector K 4 × Vector K (leafCount P)) := do
  let eqs ← equations pk.seed
  let (pub, a) := assemble pk salt (← tabulate P.tau fun e => line eqs w salt e leaves[e])
  pure (pub, a, table tree)

def preFrom (pk : PK P) (w : Vector K 2) (salt root : K) :
    Prog (O P) (Pub P × Vector K 4 × Vector K (leafCount P)) := do
  let tree ← expand salt (shape P) root
  finish pk w salt tree (← leavesWith salt (tree.map some) fun _ => ⟨(0, 0), (0, 0), 0⟩)

def pre (pk : PK P) (w : Vector K 2) : Prog (O P) (Pub P × Vector K 4 × Vector K (leafCount P)) := do
  let salt ← block
  preFrom pk w salt (← block)

/-! ## The inputs of `Hash₁`, `Hash₂` and `Hash₄` -/

def link : Nat → Pub P → Bits → Bits
  | 0, pub, a => pub.alphas.toList.flatMap pairBits ++ a
  | 1, pub, com₂ => pub.pk.bits ++ pub.com₁.toList.flatMap toBits ++ com₂
  | _, _, presigId => presigId

def place (P : Params) : Nat → Bits → Bits
  | 0, x => x.drop ((P.tau - 2) * 256)
  | 1, x => x.drop (384 + P.tail + P.tau * 256)
  | _, x => x

/-! ## Signatures -/

/-- Of the second block of each entry of `aux` only the first `tail` bits are read. -/
structure Signature (P : Params) where
  id : BitVec 256
  salt : K
  nonce : BitVec 32
  path : Vector K (tOpen P)
  coms : Vector (K × K) P.tau
  aux : Vector (K × K) P.tau
  α₁ : Vector K P.tau

/-- `α₁` of all repetitions. -/
def slopes (pub : Pub P) (a : Vector K 4) : Vector K P.tau := .ofFn fun e =>
  if e + 2 < P.tau then (pub.alphas.getD e (0, 0)).2 else if e + 2 = P.tau then a[1] else a[3]

/-- There is no signature if no counter is admissible. -/
def encode (pub : Pub P) (a : Vector K 4) (id : BitVec 256) (z : List K) : Prog (O P) (Option (Signature P)) := do
  let some (nonce, i) ← sampleChallenge id | pure none
  let (p, _) ← path pub.salt (mask i) z (tOpen P - (mask i).cover)
  pure (some ⟨id, pub.salt, nonce, .ofFn fun j => p.getD j 0, .ofFn fun e => pub.coms[e].get i[e].toNat, pub.aux,
    slopes pub a⟩)

/-- `(pub, a)` from the seeds of the open leaves. -/
def fromSeeds (pk : PK P) (salt : K) (i : Indices P) (seeds : Heap (Option K) (shape P))
    (c aux : Vector (K × K) P.tau) (α₁ : Vector K P.tau) : Prog (O P) (Pub P × Vector K 4) := do
  let eqs ← equations pk.seed
  let leaves ← leavesWith salt seeds fun e => ⟨c[e], (0, 0), 0⟩
  pure (assemble pk salt (← tabulate P.tau fun e => evalLine eqs pk.y salt e i[e].toNat leaves[e] aux[e] α₁[e]))

/-- `Rec` -/
def recompute (pk : PK P) (salt : K) (i : Indices P) (z : List K) (c aux : Vector (K × K) P.tau)
    (α₁ : Vector K P.tau) : Prog (O P) (Pub P × Vector K 4) := do
  fromSeeds pk salt i (← expandOpen salt (mask i) z) c aux α₁

/-- Algorithm 4 on `μ = Hash₃(msg)`. -/
def verify (pk : PK P) : Option (Signature P) → Prog (VerSig (O P) 2 256 1 256) Bool
  | none => pure false
  | some σ => do
    let other {α : Type} (p : Prog (O P) α) := p.lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)
    let some i ← other (deriveChallenge σ.id σ.nonce) | pure false
    let (seeds, _) ← other (expandPath σ.salt (mask i) σ.path.toList (tOpen P - (mask i).cover))
    let (pub, a) ← other (fromSeeds pk σ.salt i seeds σ.coms σ.aux σ.α₁)
    let com₂ : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.g 0 (link 0 pub (vecBits a)))
    let presigId : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.g 1 (link 1 pub (toBits com₂)))
    let id : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.last (toBits presigId) 0)
    pure (id == σ.id)

end Selection.MqomOne
