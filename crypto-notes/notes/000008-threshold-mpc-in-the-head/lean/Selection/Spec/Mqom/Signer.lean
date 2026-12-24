import Selection.Spec.Scheme
import Selection.Spec.Mqom.Routines
/-! # MQOM 3.0 with correlated trees: the parts of a selection signature -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params}

structure Pub (P : Params) where
  pk : PK P
  salt : K
  coms : Vector (Tree (K × K) P.ell) P.tau
  aux : Vector K P.tau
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

/-! ## The compact table -/

abbrev Params.entries (P : Params) : Nat := 1 + P.tau * P.ell

/-- Entry 0 is the first block of the key. Entry `1 + ℓe + j` is the sum of the first children of depth `j + 1` in
tree `e`. -/
def table (δ : K) (trees : Vector (Tree K P.ell) P.tau) : Vector K P.entries := .ofFn fun c =>
  if c.val = 0 then δ else trees[(c - 1) / P.ell]?.elim 0 (Tree.first (P.ell - 1 - (c - 1) % P.ell))

/-- Row `ℓe + j` selects entry `1 + ℓe + j`, and also entry 0 if the opened node is a second child. -/
def rows (i : Indices P) : List (Vector K P.entries) := (List.range (P.tau * P.ell)).map fun t =>
  let openedIsFirst := (i.getD (t / P.ell) 0).getLsbD (P.ell - 1 - t % P.ell)
  .ofFn fun c => if c.val = 1 + t ∨ (c.val = 0 ∧ !openedIsFirst) then 1 else 0

/-! ## Presigning -/

/-- The signer's steps after the expansion of the trees and the leaves. -/
def finish (pk : PK P) (w : Vector K 2) (salt : K) (leaves : Vector (Tree Leaf P.ell) P.tau) :
    Prog (O P) (Pub P × Vector K 4 × Vector K P.entries) := do
  let eqs ← equations pk.seed
  let (pub, a) := assemble pk salt (← tabulate P.tau fun e => line eqs w salt e leaves[e])
  pure (pub, a, table w[0] (leaves.map (·.map (·.seed))))

def allLeaves (δ salt : K) (roots : Vector K P.tau) : Prog (O P) (Vector (Tree Leaf P.ell) P.tau) :=
  tabulate P.tau fun e => do (← correlated (nodeKey P salt e) P.ell δ roots[e]).mapM (leaf salt e)

def preFrom (pk : PK P) (w : Vector K 2) (salt : K) (roots : Vector K P.tau) :
    Prog (O P) (Pub P × Vector K 4 × Vector K P.entries) := do
  finish pk w salt (← allLeaves w[0] salt roots)

def pre (pk : PK P) (w : Vector K 2) : Prog (O P) (Pub P × Vector K 4 × Vector K P.entries) := do
  let salt ← block
  preFrom pk w salt (← vec block P.tau)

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

/-- Opened nodes, for each tree by height. -/
abbrev Paths (P : Params) := Vector (Vector K P.ell) P.tau

/-- Of each entry of `aux` only the first `tail` bits are read. -/
structure Signature (P : Params) where
  id : BitVec 256
  salt : K
  nonce : BitVec 32
  paths : Paths P
  coms : Vector (K × K) P.tau
  aux : Vector K P.tau
  α₁ : Vector K P.tau

/-- The opened nodes from the output `y` of `φ_ch`. -/
def openedNodes (salt : K) (i : Indices P) (y : List K) : Prog (O P) (Paths P) := tabulate P.tau fun e => do
  let z ← recover (nodeKey P salt e) i[e].toNat P.ell fun h => y.getD (e * P.ell + (P.ell - 1 - h)) 0
  pure (.ofFn fun h => z h)

/-- `α₁` of all repetitions. -/
def slopes (pub : Pub P) (a : Vector K 4) : Vector K P.tau := .ofFn fun e =>
  if e + 2 < P.tau then (pub.alphas.getD e (0, 0)).2 else if e + 2 = P.tau then a[1] else a[3]

/-- There is no signature if no counter is admissible. -/
def encode (pub : Pub P) (a : Vector K 4) (id : BitVec 256) (y : List K) : Prog (O P) (Option (Signature P)) := do
  let some (nonce, i) ← sampleChallenge id | pure none
  pure (some ⟨id, pub.salt, nonce, ← openedNodes pub.salt i y, .ofFn fun e => pub.coms[e].get i[e].toNat, pub.aux,
    slopes pub a⟩)

/-- `Rec`: steps 5 and 6 of Algorithm 4. -/
def recompute (pk : PK P) (salt : K) (i : Indices P) (z : Paths P) (c : Vector (K × K) P.tau)
    (aux α₁ : Vector K P.tau) : Prog (O P) (Pub P × Vector K 4) := do
  let eqs ← equations pk.seed
  pure (assemble pk salt (← tabulate P.tau fun e => do
    evalLine eqs pk.y salt e i[e].toNat (← leavesWith salt e i[e].toNat z[e] ⟨0, c[e], 0, 0⟩) aux[e] α₁[e]))

/-- Algorithm 4 on `μ = Hash₃(msg)`. -/
def verify (pk : PK P) : Option (Signature P) → Prog (VerSig (O P) 2 256 1 256) Bool
  | none => pure false
  | some σ => do
    let other {α : Type} (p : Prog (O P) α) := p.lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)
    let some i ← other (deriveChallenge σ.id σ.nonce) | pure false
    let (pub, a) ← other (recompute pk σ.salt i σ.paths σ.coms σ.aux σ.α₁)
    let com₂ : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.g 0 (link 0 pub (vecBits a)))
    let presigId : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.g 1 (link 1 pub (toBits com₂)))
    let id : BitVec 256 ← ask (S := VerSig (O P) 2 256 1 256) (.last (toBits presigId) 0)
    pure (id == σ.id)

end Selection.Mqom
