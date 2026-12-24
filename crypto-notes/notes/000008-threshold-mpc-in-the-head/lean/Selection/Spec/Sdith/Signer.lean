import Selection.Spec.Sdith.Tree
/-! # SDitH 3.0: signer and verifier in form (V) of the paper, with the plain table -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

abbrev Com := Block × Block

def commitment (o : Blocks 128 11) : Com := (o[0], o[1])

/-- `r`, with the parts chk, wit and rnd of 144, 616 and 384 bits -/
def stream (o : Blocks 128 11) : Word 1144 :=
  ⟨(o[10] ++ o[9] ++ o[8] ++ o[7] ++ o[6] ++ o[5] ++ o[4] ++ o[3] ++ o[2]).setWidth 1144⟩

/-- The point of leaf `(e, i)`, by the Gray code. -/
def omega (P : Params) (e i : Nat) : K := ⟨.ofNat 128 ((i ^^^ i >>> 1) <<< (e * P.kappa))⟩

def delta (i : Indices P) : K := total P.tau fun e => omega P e (i.get e)

/-- `c` times a bit -/
def times (b : Bool) (c : K) : K := if b then c else 0

/-- `A_(k)` -/
def packed (A : Nat → K) (k : Nat) : K := total 128 fun j => xi j * A (760 + (2 - k) * 128 + j)

/-- `y_m` -/
structure Masked (P : Params) where
  /-- the corrections of the repetitions from 1 on -/
  aux : Vector (Word 1144) (P.tau - 1)
  plain : Word 144
  wit : Word 616

structure Pub (P : Params) where
  pk : PK
  salt : Block
  coms : Vector Com P.leaves
  masked : Masked P
  base : Vector K 144
  hLines : BitVec 256

/-! ## Digests -/

def comBits (c : Com) : Bits := toBits c.1 ++ toBits c.2

def auxDigest (salt : Block) (coms : Vector Com P.leaves) (aux : Vector (Word 1144) (P.tau - 1)) :
    Prog (O P) (BitVec 256) := do
  let digests ← each (fun e => hash .bavc ((List.range P.N).flatMap fun i => comBits (coms.getD (i * P.tau + e) (0, 0))))
    (List.range P.tau)
  let hCom ← hash .bavc (toBits salt ++ digests.toList.flatMap toBits)
  hash .aux (toBits hCom ++ aux.toList.flatMap fun x => toBits x.val)

/-- The rows of `M`. -/
def checkMatrix (hAux : BitVec 256) : Prog (O P) (Vector (Word 1000) 144) := do
  let x ← hash .matrix (toBits hAux)
  pure (.ofFn fun row => ⟨x.extractLsb' (1000 * row) 1000⟩)

/-- `[I | M] u` -/
def checkBits (M : Vector (Word 1000) 144) (u : Word 1144) : Word 144 :=
  ⟨bvOfFn 144 fun row => u.bit row ^^ dot (M.getD row 0).val (u.part 144 1000).val⟩

/-- `[I | M] A` -/
def check (M : Vector (Word 1000) 144) (A : Nat → K) : Vector K 144 := .ofFn fun row =>
  A row + total 1000 fun c => times (M[row].bit c) (A (144 + c))

def linesDigest (hAux : BitVec 256) (y : Masked P) (base : Vector K 144) : Prog (O P) (BitVec 256) :=
  hash .lines (toBits hAux ++ toBits y.plain.val ++ vecBits base ++ toBits y.wit.val)

def constraints (pk : PK) (hLines : BitVec 256) : Prog (O P) Constraints := do
  pure ⟨← matrix pk.seed, pk.y, ⟨← hash .gamma (toBits hLines)⟩⟩

/-! ## The signer (Algorithms 3, 10, 13 and 19) -/

/-- The steps after the expansion of the tree. -/
def prove (pk : PK) (w : Vector K 5) (salt : Block) (leaves : Leaves P) : Prog (O P) (Pub P × Vector K 4) := do
  let streams := leaves.map stream
  let r (e i : Nat) := streams.getD (i * P.tau + e) 0
  let u := total P.N (r 0)
  let aux : Vector _ (P.tau - 1) := .ofFn fun e => u + total P.N (r (e + 1))
  let V : Vector K 1144 := .ofFn fun l => total P.tau fun e => total P.N fun i => times ((r e i).bit l) (omega P e i)
  let coms := leaves.map commitment
  let hAux ← auxDigest salt coms aux
  let M ← checkMatrix hAux
  let y : Masked P := ⟨aux, checkBits M u, witness w + u.part 144 616⟩
  let base := check M (V.getD · 0)
  let hLines ← linesDigest hAux y base
  let F ← constraints pk hLines
  let G := F.eval Poly.const fun l => ⟨[.ofBool ((witness w).bit l), V.getD (144 + l) 0]⟩
  pure (⟨pk, salt, coms, y, base, hLines⟩, .ofFn fun k => G.coeff (k + 1) +
    (if k ≤ 2 then packed (fun l => .ofBool (u.bit l)) k else 0) + if 1 ≤ k then packed (V.getD · 0) (k - 1) else 0)

abbrev Params.entries (P : Params) : Nat := 2 * P.leaves - 2

def preFrom (pk : PK) (w : Vector K 5) (salt root : Block) : Prog (O P) (Pub P × Vector K 4 × Vector K P.entries) := do
  let (nodes, leaves) ← expand salt ⟨[(1, root)], []⟩
  let (pub, a) ← prove pk w salt leaves
  pure (pub, a, .ofFn fun j => ⟨nodes.getD (j + 2) 0⟩)

/-- Entry `j` of the table is node `j + 2`. -/
def pre (pk : PK) (w : Vector K 5) : Prog (O P) (Pub P × Vector K 4 × Vector K P.entries) := do
  let salt ← bits 128
  preFrom pk w salt (← bits 128)

def rows (i : Indices P) : List (Vector K P.entries) := i.cover.map fun v => .ofFn fun j => if j.val + 2 = v then 1 else 0

def link (pub : Pub P) (a : Bits) : Bits := pub.pk.bits ++ toBits pub.hLines ++ a

/-! ## The verifier (Algorithms 4, 12, 14 and 20) -/

def leafOf (c : Com) (θ : Blocks 128 9) : Blocks 128 11 := #v[c.1, c.2] ++ θ

/-- The opened nodes are `z`, and the hidden leaves have the commitments `c` and the streams `θ`, by repetition. -/
def openingOf (i : Indices P) (z : List Block) (c : Vector Com P.tau) (θ : Vector (Blocks 128 9) P.tau) :
    Opening 128 11 := ⟨i.cover.zip z, i.leaves.zip (List.zipWith leafOf c.toList θ.toList)⟩

/-- `α₁` from the equation of the verifier. -/
def firstCoefficient (F : Constraints) (Δ : K) (wit : Word 616) (q : Nat → K) (free : Vector K 3) : K :=
  let δ := inverse Δ
  Δ * F.eval id (fun l => δ * q (144 + l) + .ofBool (wit.bit l)) +
    total 3 fun k => (free.getD k 0 + packed q k) * δ ^ (k + 1)

/-- `Rec`, where `free` is `(α₂, α₃, α₄)`. Hidden leaves have the weight 0 in `q`. -/
def recompute (pk : PK) (salt : Block) (i : Indices P) (z : List Block) (c : Vector Com P.tau) (y : Masked P)
    (free : Vector K 3) : Prog (O P) (Pub P × Vector K 4) := do
  let (_, leaves) ← expand salt (openingOf i z c (.replicate _ (.replicate _ 0)))
  let streams := leaves.map stream
  let q : Vector K 1144 := .ofFn fun l => total P.tau fun e =>
    let ω := omega P e (i.get e)
    total P.N (fun j => times ((streams.getD (j * P.tau + e) 0).bit l) (omega P e j + ω)) +
      if e = 0 then 0 else times ((y.aux.getD (e - 1) 0).bit l) ω
  let Δ := delta i
  let coms := leaves.map commitment
  let hAux ← auxDigest salt coms y.aux
  let M ← checkMatrix hAux
  let base := check M (q.getD · 0) + .ofFn fun row => times (y.plain.bit row) Δ
  let hLines ← linesDigest hAux y base
  let F ← constraints pk hLines
  pure (⟨pk, salt, coms, y, base, hLines⟩, #v[firstCoefficient F Δ y.wit (q.getD · 0) free, free[0], free[1], free[2]])

/-! ## Signatures -/

structure Signature (P : Params) where
  salt : Block
  /-- by decreasing node number, padded with zeros -/
  path : Vector Block P.tOpen
  /-- by increasing node number -/
  coms : Vector Com P.tau
  masked : Masked P
  free : Vector K 3
  row : BitVec 256
  ctr : BitVec 32

/-- The entries `xs` for the names `names`, listed for the names `names'`. -/
def rearrange [Inhabited α] (names names' : List Nat) (xs : List α) : List α :=
  names'.map fun v => ((names.zip xs).lookup v).getD default

def pathOrder (i : Indices P) : List Nat := i.cover.mergeSort (· ≥ ·)
def leafOrder (i : Indices P) : List Nat := i.leaves.mergeSort (· ≤ ·)

/-- There is no signature if no counter is admissible. -/
def encode (pub : Pub P) (a : Vector K 4) (row : BitVec 256) (z : List K) : Prog (O P) (Option (Signature P)) := do
  let some (ctr, i) ← sampleChallenge row | pure none
  let path := rearrange i.cover (pathOrder i) (z.map (·.val))
  pure (some ⟨pub.salt, .ofFn fun j => path.getD j 0,
    .ofFn fun j => pub.coms.getD ((leafOrder i).getD j 0 - P.leaves) (0, 0), pub.masked, #v[a[1], a[2], a[3]], row, ctr⟩)

def verify (pk : PK) : Option (Signature P) → Prog (VerSig (O P) 0 256 1 256) Bool
  | none => pure false
  | some σ => do
    let other {α : Type} (p : Prog (O P) α) := p.lift fun q => ask (S := VerSig (O P) 0 256 1 256) (.other q)
    let some i ← other (challengeAt σ.row σ.ctr) | pure false
    if (σ.path.toList.drop i.cover.length).any (· != 0) then pure false else
    let c := rearrange (leafOrder i) i.leaves σ.coms.toList
    let (pub, a) ← other (recompute pk σ.salt i (rearrange (pathOrder i) i.cover σ.path.toList)
      (.ofFn fun e => c.getD e (0, 0)) σ.masked σ.free)
    let row : BitVec 256 ← ask (S := VerSig (O P) 0 256 1 256) (.last (link pub (vecBits a)) 0)
    pure (row == σ.row)

end Selection.Sdith
