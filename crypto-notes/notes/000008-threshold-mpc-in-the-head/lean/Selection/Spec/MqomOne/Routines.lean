import Selection.Spec.Mqom.Routines
import Selection.Spec.MqomOne.Heap
/-!
# MQOM 3.0 with one tree: the routines (algorithm numbers refer to the specification)

Keys, fields, `Γ` and grinding are those of the correlated-tree sets with the same parameters.
-/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Params}

/-- the number of nodes in a signature -/
def tOpen : Params → Nat | .fast => 119 | .short => 120 | _ => 110
/-- `⌈log₂ τN⌉` -/
def depth : Params → Nat | .fast => 13 | .short => 15 | .shorterCt => 16 | .shorterOt => 17
abbrev leafCount (P : Params) : Nat := P.tau * 2 ^ P.ell
def shape (P : Params) : Shape := heap (leafCount P) (depth P) 1

/-- Leaf `i` of repetition `e` is leaf number `τi + e`. -/
def mask (i : Indices P) : Heap Bool (shape P) :=
  .ofFn (fun j => (i.getD (j % P.tau) 0).toNat == j / P.tau) (shape P) 0

/-! ## Seeds and the tree (Algorithms 24 to 33 and 35) -/

def tweak (salt : K) (selector index : Nat) : K :=
  ⟨BitVec.ofNat 24 (selector + 4 * index) ++ salt.val.extractLsb' 0 104⟩

def expand (salt : K) : (s : Shape) → K → Prog (O P) (Heap K s)
  | .leaf, u => pure (.leaf u)
  | .node id l r, u => do
    let c ← dm (tweak salt 2 id) u
    pure (.node (← expand salt l c) (← expand salt r (c + u)))

/-- The open leaves, from the opened nodes `z`. -/
def expandOpen (salt : K) : {s : Shape} → Heap Bool s → (z : List K) → Prog (O P) (Heap (Option K) s)
  | _, .leaf b, z => pure (.leaf (if b then none else some (z.headD 0)))
  | .node id l r, .node ml mr, z =>
    if ml.hidden || mr.hidden then do
      pure (.node (← expandOpen salt ml (z.take ml.cover)) (← expandOpen salt mr (z.drop ml.cover)))
    else do pure ((← expand salt (.node id l r) (z.headD 0)).map some)

/-- Replace an open node by its children, from the left, while `spare` places are left. -/
def spread (salt : K) : (s : Shape) → K → (spare : Nat) → Prog (O P) (List K × Nat)
  | .node id l r, u, spare + 1 => do
    let c ← dm (tweak salt 2 id) u
    let (p, spare) ← spread salt l c spare
    let (q, spare) ← spread salt r (c + u) spare
    pure (p ++ q, spare)
  | _, u, spare => pure ([u], spare)

/-- The path of a signature from the opened nodes (Algorithms 27 and 28). -/
def path (salt : K) : {s : Shape} → Heap Bool s → (z : List K) → (spare : Nat) → Prog (O P) (List K × Nat)
  | _, .leaf b, z, spare => pure (if b then [] else [z.headD 0], spare)
  | .node id l r, .node ml mr, z, spare =>
    if ml.hidden || mr.hidden then do
      let (p, spare) ← path salt ml (z.take ml.cover) spare
      let (q, spare) ← path salt mr (z.drop ml.cover) spare
      pure (p ++ q, spare)
    else spread salt (.node id l r) (z.headD 0) spare

/-- The leaves below an open node from the front of a path, and the rest of the path. -/
def gather (salt : K) : (s : Shape) → (p : List K) → (spare : Nat) → Prog (O P) (Heap K s × List K × Nat)
  | .node _ l r, p, spare + 1 => do
    let (left, p, spare) ← gather salt l p spare
    let (right, p, spare) ← gather salt r p spare
    pure (.node left right, p, spare)
  | s, p, spare => do pure (← expand salt s (p.headD 0), p.tail, spare)

/-- The open leaves from a path (Algorithm 29). -/
def expandPath (salt : K) : {s : Shape} → Heap Bool s → (p : List K) → (spare : Nat) →
    Prog (O P) (Heap (Option K) s × List K × Nat)
  | _, .leaf b, p, spare => pure (if b then (.leaf none, p, spare) else (.leaf (some (p.headD 0)), p.tail, spare))
  | .node id l r, .node ml mr, p, spare =>
    if ml.hidden || mr.hidden then do
      let (left, p, spare) ← expandPath salt ml p spare
      let (right, p, spare) ← expandPath salt mr p spare
      pure (.node left right, p, spare)
    else do
      let (t, p, spare) ← gather salt (.node id l r) p spare
      pure (t.map some, p, spare)

/-- The commitment of a seed, and its stream `w, v`: a share of the key, then a share of the mask. -/
structure Leaf where
  com : K × K
  w : K × K
  v : K

def leaf (salt : K) (e : Nat) (u : K) : Prog (O P) Leaf := do
  let com := (← dm (tweak salt 0 e) u, ← dm (tweak salt 1 e) u)
  pure ⟨com, (← dm (tweak salt 3 e) u, ← dm (tweak salt 3 (e + 64)) u), ← dm (tweak salt 3 (e + 128)) u⟩

/-- The leaves of each repetition, with `hidden e` where the seed is missing. -/
def leavesWith (salt : K) (seeds : Heap (Option K) (shape P)) (hidden : Fin P.tau → Leaf) :
    Prog (O P) (Vector (Tree Leaf P.ell) P.tau) :=
  let seeds := seeds.toList.toArray
  tabulate P.tau fun e => (treeOfFn P.ell fun j => seeds.getD (P.tau * j + e) none).mapM fun u =>
    u.elim (pure (hidden e)) (leaf salt e)

/-! ## Lines and answers (Algorithms 5 to 8, 11, 12, 14 and 20) -/

structure Line (P : Params) where
  coms : Tree (K × K) P.ell
  aux : K × K
  com₁ : BitVec 256
  α₀ : K
  α₁ : K

def lineCommit (salt : K) (e : Nat) (coms : Tree (K × K) P.ell) (aux : K × K) : Prog (O P) (BitVec 256) :=
  hash .hash7 (toBits (BitVec.ofNat 8 e) ++ toBits salt.val ++ coms.toList.flatMap pairBits ++
    toBits aux.1.val ++ toBits (aux.2.val.setWidth P.tail))

/-- The signer. -/
def line (eqs : Equations P) (w : Vector K 2) (salt : K) (e : Nat) (t : Tree Leaf P.ell) : Prog (O P) (Line P) := do
  let x := solution w
  let x₀ : Vector (L P) P.n := .ofFn fun c => t.total fun i s => omega i * coord s.w.1 s.w.2 c
  let u₀ : Vector (L P) P.eta := .ofFn fun c => t.total fun i s => omega i * elem (maskShare P s.w.2 s.v).val c
  let u₁ : Vector (L P) P.eta := .ofFn fun c => t.total fun _ s => elem (maskShare P s.w.2 s.v).val c
  let aux := (w[0] + (t.map (·.w.1)).sum, cut P (w[1] + (t.map (·.w.2)).sum))
  let com₁ ← lineCommit salt e (t.map (·.com)) aux
  let z₀ := eqs.map fun q => dot (mulVec q.A x₀) x₀
  let z₁ := eqs.map fun q => dot (mulVec q.A x₀) x + dot (mulVec q.A x + q.b) x₀
  let Γ ← gamma com₁
  pure ⟨t.map (·.com), aux, com₁, ⟨pack (u₀ + mulVec Γ z₀) 128⟩, ⟨pack (u₁ + mulVec Γ z₁) 128⟩⟩

/-- The verifier. Leaf `i` has the weight 0 in the sums. -/
def evalLine (eqs : Equations P) (y : Vector (L P) P.m) (salt : K) (e i : Nat) (t : Tree Leaf P.ell) (aux : K × K)
    (α₁ : K) : Prog (O P) (Line P) := do
  let r : L P := omega i
  let vx : Vector (L P) P.n := .ofFn fun c =>
    r * coord aux.1 aux.2 c + t.total fun j s => (r + omega j) * coord s.w.1 s.w.2 c
  let vu : Vector (L P) P.eta := .ofFn fun c => t.total fun j s => (r + omega j) * elem (maskShare P s.w.2 s.v).val c
  let com₁ ← lineCommit salt e (t.map (·.com)) aux
  let vz : Vector (L P) P.m := .ofFn fun j => dot (mulVec eqs[j].A vx + scale r eqs[j].b) vx + y[j] * (r * r)
  let Γ ← gamma com₁
  pure ⟨t.map (·.com), aux, com₁, ⟨pack (vu + mulVec Γ vz + scale r (.ofFn fun c => elem α₁.val c)) 128⟩, α₁⟩

/-! ## The challenge (Algorithms 9, 10, 16 and 26) -/

def deriveChallenge (id : BitVec 256) (nonce : BitVec 32) : Prog (O P) (Option (Indices P)) := do
  pure ((← Mqom.deriveChallenge id nonce).filter fun i => (mask i).cover ≤ tOpen P)

/-- The first admissible one among the last `left` of the `2 ^ 32` counters. -/
def search (id : BitVec 256) : (left : Nat) → Prog (O P) (Option (BitVec 32 × Indices P))
  | 0 => pure none
  | left + 1 => do
    let nonce := BitVec.ofNat 32 (2 ^ 32 - 1 - left)
    match ← deriveChallenge id nonce with
    | some i => pure (some (nonce, i))
    | none => search id left

def sampleChallenge (id : BitVec 256) : Prog (O P) (Option (BitVec 32 × Indices P)) := search id (2 ^ 32)

end Selection.MqomOne
