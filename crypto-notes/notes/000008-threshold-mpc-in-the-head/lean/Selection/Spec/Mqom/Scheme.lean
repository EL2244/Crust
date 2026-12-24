import Selection.Spec.PreGame
import Selection.Spec.Laws.Mqom
/-! # MQOM as a selection signature, its simulator, and the signer with given values on the hidden paths -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {S : Sig}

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
  l := P.entries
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

/-- The hidden leaves: those of the challenge, or uniform ones if `sel` failed. -/
def indices : Option (BitVec 32 × Indices P) → Prog S (Indices P)
  | some ch => pure ch.2
  | none => vec (bits P.ell) P.tau

def blockPair : Prog S (K × K) := do pure (← block, ← block)

/-- The values that the compact table releases, from the opened nodes. -/
def released (salt : K) (i : Indices P) (z : Paths P) : Prog (O P) (List K) := do
  let trees ← tabulate P.tau fun e => expandOpen (nodeKey P salt e) i[e].toNat (z[e].getD · 0) P.ell
  pure ((List.range (P.tau * P.ell)).map fun t => trees[t / P.ell]?.elim 0 fun tree =>
    (tree.map (·.getD 0)).side (i.getD (t / P.ell) 0).toNat (P.ell - 1 - t % P.ell))

def sim : (scheme P).Simulator := fun pk ch => do
  let i ← indices ch
  let salt ← block
  let z ← vec (vec block P.ell) P.tau
  let c ← vec blockPair P.tau
  let aux ← vec block P.tau
  let α₁ ← vec block P.tau
  let (pub, a) ← recompute pk salt i z c (aux.map (cut P)) α₁
  pure (pub, a, ← if ch.isSome then released salt i z else pure [])

/-- `Pre` in which the opened nodes are `z`, and the hidden leaves have the commitments `c` and the streams
`(θw, θv)`. The seed of a hidden leaf is the first block of the key plus the opened nodes. -/
def preWith (pk : PK P) (w : Vector K 2) (salt : K) (i : Indices P) (z : Paths P) (c : Vector (K × K) P.tau)
    (θw θv : Vector K P.tau) : Prog (O P) (scheme P).Presig := do
  finish pk w salt (← tabulate P.tau fun e =>
    leavesWith salt e i[e].toNat z[e] ⟨w[0] + z[e].toList.sum, c[e], θw[e], θv[e]⟩)

/-- The real triple with uniform values on the hidden paths. -/
def uniformTriple (pk : PK P) (w : Vector K 2) (ch : Option (scheme P).Ch) : Prog (O P) (scheme P).Triple := do
  let i ← indices ch
  let salt ← block
  let z ← vec (vec block P.ell) P.tau
  let c ← vec blockPair P.tau
  let θw ← vec block P.tau
  let θv ← vec block P.tau
  let p ← preWith pk w salt i z c θw θv
  pure (p.1, p.2.1, (scheme P).phi ch p.2.2)

end Selection.Mqom
