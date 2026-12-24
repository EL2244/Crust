import Selection.Spec.Mqom.Tree
/-! # MQOM 3.0 with correlated trees: the routines (algorithm numbers refer to the specification) -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind

/-- The hash functions other than `Hash₁`, `Hash₂` and `Hash₄`. -/
inductive Tag where
  | xof0 | hash3 | xof5 | xof6 | hash7 | xof8
  deriving DecidableEq

def Tag.len (P : Params) : Tag → Nat
  | xof0 => 128 | hash3 => 256 | xof5 => 448 | xof6 => 16 * P.tau | hash7 => 256 | xof8 => 128 * P.m

/-- The cipher, its inverse, which the scheme does not call, and the hash functions. -/
inductive Call where
  | enc (k p : K)
  | dec (k c : K)
  | hash (t : Tag) (x : Bits)

abbrev O (P : Params) : Sig := ⟨Call, fun | .enc .. => K | .dec .. => K | .hash t _ => BitVec (t.len P)⟩

variable {P : Params} {S : Sig} {α : Type}

def enc (k p : K) : Prog (O P) K := ask (S := O P) (.enc k p)
def hash (t : Tag) (x : Bits) : Prog (O P) (BitVec (t.len P)) := ask (S := O P) (.hash t x)
def block : Prog S K := do pure ⟨← bits 128⟩

def tabulate : (n : Nat) → (Fin n → Prog S α) → Prog S (Vector α n)
  | 0, _ => pure #v[]
  | n + 1, f => do pure ((← tabulate n fun i => f i.castSucc).push (← f (.last n)))

/-! ## Keys (Algorithms 1, 2 and 36) -/

structure Equation (P : Params) where
  A : Vector (Vector (L P) P.n) P.n
  b : Vector (L P) P.n

abbrev Equations (P : Params) := Vector (Equation P) P.m

structure PK (P : Params) where
  seed : BitVec 256
  y : Vector (L P) P.m

def PK.bits (pk : PK P) : Bits := toBits pk.seed ++ toBits (pack pk.y (128 + P.tail))

def equations (seed : BitVec 256) : Prog (O P) (Equations P) := tabulate P.m fun i => do
  let k ← hash .xof0 (toBits seed ++ toBits (BitVec.ofNat 16 i))
  let stream ← tabulate P.ne fun t => enc ⟨k⟩ ⟨.ofNat _ t⟩
  let next (t : Nat) : L P := elem (stream.getD (t / P.eta) 0).val (t % P.eta)
  pure ⟨.ofFn fun j => .ofFn fun c => if c ≤ j then next (j * (j + 1) / 2 + c) else 0, .ofFn fun c => next (P.tri + c)⟩

/-- The solution as a vector over the extension field. -/
def solution (w : Vector K 2) : Vector (L P) P.n := .ofFn (coord w[0] w[1])

def publicKey (w : Vector K 2) (seed : BitVec 256) : Prog (O P) (PK P) := do
  pure ⟨seed, (← equations seed).map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)⟩

/-- Bits of `w` beyond the length of the key are never read. -/
def gen : Prog (O P) (PK P × Vector K 2) := do
  let w ← vec block 2
  pure (← publicKey w (← bits 256), w)

/-! ## Seeds and trees (Algorithms 21 to 23 and 30 to 34) -/

def psi (u : K) : K :=
  ⟨u.val.extractLsb' 0 64 ++ (u.val.extractLsb' 0 64 ^^^ u.val.extractLsb' 64 64)⟩

def tweak (salt : K) (selector index : Nat) : K :=
  ⟨BitVec.ofNat 16 (selector + 4 * index) ++ salt.val.extractLsb' 0 112⟩

def dm (k u : K) : Prog (O P) K := do pure ((← enc k u) + psi u)

/-- The key under which a node of height `h` of tree `e` gives its first child. -/
def nodeKey (P : Params) (salt : K) (e h : Nat) : K := tweak salt 2 (e + 64 * (P.ell - h))

/-- The leaves below a node of height `h`. -/
def expand (key : Nat → K) : (h : Nat) → K → Prog (O P) (Tree K h)
  | 0, u => pure (.leaf u)
  | h + 1, u => do
    let c ← dm (key (h + 1)) u
    pure (.node (← expand key h c) (← expand key h (c + u)))

/-- The tree with the nodes `ρ` and `ρ + δ` at depth 1. -/
def correlated (key : Nat → K) : (d : Nat) → (δ ρ : K) → Prog (O P) (Tree K d)
  | 0, δ, _ => pure (.leaf δ)
  | d + 1, δ, ρ => do pure (.node (← expand key d ρ) (← expand key d (ρ + δ)))

/-- All leaves but leaf `i`, from the opened nodes `z h`. -/
def expandOpen (key : Nat → K) (i : Nat) (z : Nat → K) : (d : Nat) → Prog (O P) (Tree (Option K) d)
  | 0 => pure (.leaf none)
  | d + 1 => do
    let opened := (← expand key d (z d)).map some
    let rest ← expandOpen key i z d
    pure (if i.testBit d then .node opened rest else .node rest opened)

/-- The opened nodes from the released values `y h`, from the top down: expand the opened node, and remove the
nodes below it from the values for smaller heights. -/
def recover (key : Nat → K) (i : Nat) : (d : Nat) → (y : Nat → K) → Prog (O P) (Nat → K)
  | 0, _ => pure fun _ => 0
  | d + 1, y => do
    let opened ← expand key d (y d)
    let z ← recover key i d fun h => y h + opened.side i h
    pure fun h => if h = d then y d else z h

/-- A seed, its commitment, and its stream `w, v`: a share of the rest of the key, then a share of the mask. -/
structure Leaf where
  seed : K
  com : K × K
  w : K
  v : K

def leaf (salt : K) (e : Nat) (u : K) : Prog (O P) Leaf := do
  let com := (← dm (tweak salt 0 e) u, ← dm (tweak salt 1 e) u)
  let base ← enc (tweak salt 3 e) u
  pure ⟨u, com, (← enc (tweak salt 3 (e + 64)) u) + base, (← enc (tweak salt 3 (e + 128)) u) + base⟩

/-- The open leaves of tree `e`, and `hidden` in the place of leaf `i`. -/
def leavesWith (salt : K) (e i : Nat) (z : Vector K P.ell) (hidden : Leaf) : Prog (O P) (Tree Leaf P.ell) := do
  (← expandOpen (nodeKey P salt e) i (z.getD · 0) P.ell).mapM fun u => u.elim (pure hidden) (leaf salt e)

/-! ## Lines and answers (Algorithms 5 to 8, 11 to 13 and 19) -/

/-- What one repetition contributes to `pub` and `a`. -/
structure Line (P : Params) where
  coms : Tree (K × K) P.ell
  aux : K
  com₁ : BitVec 256
  α₀ : K
  α₁ : K

def pairBits (c : K × K) : Bits := toBits c.1.val ++ toBits c.2.val

def lineCommit (salt : K) (e : Nat) (coms : Tree (K × K) P.ell) (aux : K) : Prog (O P) (BitVec 256) :=
  hash .hash7 (toBits (BitVec.ofNat 8 e) ++ toBits salt.val ++ coms.toList.flatMap pairBits ++
    toBits (aux.val.setWidth P.tail))

def gamma (com₁ : BitVec 256) : Prog (O P) (Vector (Vector (L P) P.m) P.eta) := do
  let x ← hash .xof8 (toBits com₁)
  pure (.ofFn fun r => .ofFn fun c => elem x (r * P.m + c))

/-- The signer. -/
def line (eqs : Equations P) (w : Vector K 2) (salt : K) (e : Nat) (t : Tree Leaf P.ell) : Prog (O P) (Line P) := do
  let x := solution w
  let x₀ : Vector (L P) P.n := .ofFn fun c => t.total fun i s => omega i * coord s.seed s.w c
  let u₀ : Vector (L P) P.eta := .ofFn fun c => t.total fun i s => omega i * elem (maskShare P s.w s.v).val c
  let u₁ : Vector (L P) P.eta := .ofFn fun c => t.total fun _ s => elem (maskShare P s.w s.v).val c
  let aux := cut P (w[1] + (t.map (·.w)).sum)
  let com₁ ← lineCommit salt e (t.map (·.com)) aux
  let z₀ := eqs.map fun q => dot (mulVec q.A x₀) x₀
  let z₁ := eqs.map fun q => dot (mulVec q.A x₀) x + dot (mulVec q.A x + q.b) x₀
  let Γ ← gamma com₁
  pure ⟨t.map (·.com), aux, com₁, ⟨pack (u₀ + mulVec Γ z₀) 128⟩, ⟨pack (u₁ + mulVec Γ z₁) 128⟩⟩

/-- The verifier. Leaf `i` has the weight 0 in the sums. -/
def evalLine (eqs : Equations P) (y : Vector (L P) P.m) (salt : K) (e i : Nat) (t : Tree Leaf P.ell) (aux α₁ : K) :
    Prog (O P) (Line P) := do
  let r : L P := omega i
  let vx : Vector (L P) P.n := .ofFn fun c => r * coord 0 aux c + t.total fun j s => (r + omega j) * coord s.seed s.w c
  let vu : Vector (L P) P.eta := .ofFn fun c => t.total fun j s => (r + omega j) * elem (maskShare P s.w s.v).val c
  let com₁ ← lineCommit salt e (t.map (·.com)) aux
  let vz : Vector (L P) P.m := .ofFn fun j => dot (mulVec eqs[j].A vx + scale r eqs[j].b) vx + y[j] * (r * r)
  let Γ ← gamma com₁
  pure ⟨t.map (·.com), aux, com₁, ⟨pack (vu + mulVec Γ vz + scale r (.ofFn fun c => elem α₁.val c)) 128⟩, α₁⟩

/-! ## The challenge (Algorithms 9 and 10) -/

abbrev Indices (P : Params) := Vector (BitVec P.ell) P.tau

def deriveChallenge (id : BitVec 256) (nonce : BitVec 32) : Prog (O P) (Option (Indices P)) := do
  let x ← hash .xof5 (toBits id)
  let c₀ ← enc ⟨0b10#2 ++ x.extractLsb' 192 126⟩ ⟨nonce ++ x.extractLsb' 0 96⟩
  let c₁ ← enc ⟨0b11#2 ++ x.extractLsb' 320 126⟩ ⟨nonce ++ x.extractLsb' 96 96⟩
  if (c₀ + c₁).val.extractLsb' 0 (P.w - 1) = 0 then
    let words ← hash .xof6 (toBits id ++ toBits nonce ++ toBits c₀.val ++ toBits c₁.val)
    pure (some (.ofFn fun e => words.extractLsb' (16 * e) P.ell))
  else pure none

/-- The first admissible one among the last `left` of the `2 ^ 32` counters. -/
def search (id : BitVec 256) : (left : Nat) → Prog (O P) (Option (BitVec 32 × Indices P))
  | 0 => pure none
  | left + 1 => do
    let nonce := BitVec.ofNat 32 (2 ^ 32 - 1 - left)
    match ← deriveChallenge id nonce with
    | some i => pure (some (nonce, i))
    | none => search id left

def sampleChallenge (id : BitVec 256) : Prog (O P) (Option (BitVec 32 × Indices P)) := search id (2 ^ 32)

end Selection.Mqom
