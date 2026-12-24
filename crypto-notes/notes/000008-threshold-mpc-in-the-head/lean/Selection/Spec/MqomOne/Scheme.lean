import Selection.Spec.Mqom.Scheme
import Selection.Spec.Laws.MqomOne
/-! # MQOM with one tree as a selection signature, its simulator, and the signer with given hidden values -/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Params}

/-- `g₁ = Hash₁`, `g₂ = Hash₂` and `H = Hash₄`. The row is one value. -/
abbrev scheme (P : Params) : Scheme where
  lam := 128
  O := O P
  PK := PK P
  Pub := Pub P
  Ch := BitVec 32 × Indices P
  Signature := Option (Signature P)
  r := 2
  k := 4
  l := leafCount P
  d := 2
  γ := 256
  c := 1
  h := 256
  gen := gen
  pre := pre
  link j pub _ := link j pub
  place := place P
  place_link j pub _ v _ _ := place_link j pub v
  sel R := sampleChallenge R[0]
  sel_det _ := det_search _ _
  rows ch := rows ch.2
  enc pub a _ R := encode pub a R[0]
  verify pk _ := verify pk

def sim : (scheme P).Simulator := fun pk ch => do
  let i ← indices ch
  let salt ← block
  let z ← vec block (mask i).cover
  let c ← vec blockPair P.tau
  let aux ← vec blockPair P.tau
  let α₁ ← vec block P.tau
  let (pub, a) ← recompute pk salt i z.toList c (aux.map fun a => (a.1, cut P a.2)) α₁
  pure (pub, a, if ch.isSome then z.toList else [])

/-- The tree with the given open leaves and the seed `β e` at the hidden leaf of repetition `e`. -/
def fill (seeds : Heap (Option K) (shape P)) (β : Vector K P.tau) : Heap K (shape P) :=
  let seeds := seeds.toList.toArray
  .ofFn (fun j => (seeds.getD j none).getD (β.getD (j % P.tau) 0)) (shape P) 0

/-- `Pre` in which the opened nodes are `z`, and the hidden leaves have the seeds `β`, the commitments `c` and the
streams `(θw, θv)`. -/
def preWith (pk : PK P) (w : Vector K 2) (salt : K) (i : Indices P) (z : List K) (β : Vector K P.tau)
    (c θw : Vector (K × K) P.tau) (θv : Vector K P.tau) : Prog (O P) (scheme P).Presig := do
  let seeds ← expandOpen salt (mask i) z
  finish pk w salt (fill seeds β) (← leavesWith salt seeds fun e => ⟨c[e], θw[e], θv[e]⟩)

/-- The real triple with uniform values at the opened nodes and the hidden leaves. -/
def uniformTriple (pk : PK P) (w : Vector K 2) (ch : Option (scheme P).Ch) : Prog (O P) (scheme P).Triple := do
  let i ← indices ch
  let salt ← block
  let z ← vec block (mask i).cover
  let c ← vec blockPair P.tau
  let θw ← vec blockPair P.tau
  let θv ← vec block P.tau
  let β ← vec block P.tau
  let p ← preWith pk w salt i z.toList β c θw θv
  pure (p.1, p.2.1, (scheme P).phi ch p.2.2)

end Selection.MqomOne
