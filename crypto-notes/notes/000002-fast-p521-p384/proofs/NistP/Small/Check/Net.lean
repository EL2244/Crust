import Isa.Sym.Value
import NistP.SmallBase.Check.TraceSym
import Isa.IR
/-!
# From a function on words to residues and numbers

A whole call is a straight-line function on words whose calls are units.  Each unit has a meaning: lanes that take groups of
its arguments as elements or numbers and give groups of its results.  The checker derives facts about groups of nodes.
The types of the first part are in statements; the checker is not trusted (Small/Net.lean).
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace
abbrev Node := Isa.Atom

/-- A group of words, by their places in a list: an element of a class of bounds, data of a kind (0: a number, lowest word first), bits of a word. -/
inductive Arg where
  | elem (cls : Nat) (pos : List Nat) | data (kind : Nat) (pos : List Nat) | bits (pos lo len : Nat) | const (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- var: an argument; cast: the residue of a result of the lane's function on data. -/
inductive Expr where
  | var (i : Nat) | cast (j : Nat) | num (n : Nat) | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr)
  deriving DecidableEq, Repr, Inhabited

/-- fields: the word begins with fields of these widths, which hold these results. -/
inductive Out where
  | elem (cls : Nat) (pos : List Nat) (e : Expr) | data (kind : Nat) (pos : List Nat) (j : Nat) | fields (pos : Nat) (l : List (Nat × Nat))
  deriving DecidableEq, Repr, Inhabited

/-- name: a function on data with its condition, or "" -/
structure Lane where
  name : String
  ins : List Arg
  outs : List Out
  fixed : List (Nat × Isa.W) := []      -- arguments that have to be these constants
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the inputs: an element with the residue of input h, data described by it, or bytes from number first on. -/
inductive Given where
  | elem (cls : Nat) (pos : List Nat) (h : Nat) | data (kind : Nat) (pos : List Nat) (h : Nat) | bytes (pos h first count : Nat)
  | num (cls : Nat) (pos : List Nat) (n : Nat)      -- an element with this residue
  deriving DecidableEq, Repr, Inhabited

def Given.below (n : Nat) : Given → Bool
  | .elem _ pos _ | .data _ pos _ | .num _ pos _ => pos.all (· < n)
  | .bytes pos .. => pos < n
def Given.input : Given → Nat
  | .elem _ _ h | .data _ _ h | .bytes _ h .. => h
  | .num .. => 0

structure Step where
  f : Isa.Fn
  means : Nat → List Lane
  want : List Arg

def Arg.under (n : Nat) : Arg → Bool
  | .elem _ pos | .data _ pos => pos.all (· < n)
  | _ => true

inductive Fact where
  | elem (cls : Nat) (l : List Node) (q : Poly) | data (kind : Nat) (l : List Node) (d : DT) | fields (a : Node) (l : List (Nat × DT))
  deriving Inhabited

def Fact.key : Fact → Nat
  | .elem _ (.n i :: _) _ | .data _ (.n i :: _) _ | .fields (.n i) _ => i
  | _ => 0

theorem same_iff {a b : Node} : a.same b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Isa.Atom.same, BitVec.toNat_inj]
def sameNodes : List Node → List Node → Bool
  | [], [] => true
  | a :: l, b :: r => bif a.same b then sameNodes l r else false
  | _, _ => false
theorem sameNodes_iff : ∀ {l r}, sameNodes l r = true ↔ l = r
  | [], [] => by simp [sameNodes]
  | [], _ :: _ | _ :: _, [] => by simp [sameNodes]
  | a :: l, b :: r => by simp [sameNodes, ← same_iff, ← sameNodes_iff (l := l)]
/-- Comparisons that are short in the kernel -/
local instance (priority := high) nodeEq : DecidableEq Node := fun _ _ => decidable_of_iff _ same_iff
local instance (priority := high) nodesEq : DecidableEq (List Node) := fun _ _ => decidable_of_iff _ sameNodes_iff

structure Net where
  facts : Isa.Sym.Trie (List Fact)
  needs : List (String × List DT)

def Net.add (s : Net) (f : Fact) : Net := { s with facts := s.facts.set f.key (f :: (s.facts.get f.key).getD []) }
def Net.near (s : Net) : List Node → List Fact
  | .n i :: _ => (s.facts.get i).getD []
  | _ => []

/-- Arguments or results, by their places -/
abbrev Nodes := Nat → Node
def nodesOf (l : List Node) : Nodes := (l.getD · (.c 0))
def from' (i k : Nat) : Nodes := fun j => if j < k then .n (i + j) else .c 0
def pick (a : Nodes) (pos : List Nat) : List Node := pos.map a
/-- Without the zeros at the top. -/
def trim : List Node → List Node
  | [] => []
  | a :: r => match trim r with
    | [] => if a = .c 0 then [] else [a]
    | t => a :: t

def raw (base : Nat → Nat) : Node → DT
  | .c v => .num v.toNat
  | .n i => .inp (base i)

def constant : List Node → Option Nat
  | [] => some 0
  | .c v :: r => (constant r).map (v.toNat + 2 ^ 64 * ·)
  | _ => none

def skip : List (Nat × DT) → Nat → Option (List (Nat × DT))
  | l, 0 => some l
  | [], _ => none
  | f :: r, lo => if f.1 ≤ lo then skip r (lo - f.1) else none

def upTo : List (Nat × DT) → Nat → Option (List (Nat × DT))
  | _, 0 => some []
  | [], _ => none
  | f :: r, len => if f.1 ≤ len then (upTo r (len - f.1)).map (f :: ·) else none

/-- Fields that fill len bits of the word from bit lo on. -/
def Net.cover (s : Net) (base : Nat → Nat) (a : Node) (lo len : Nat) : List (Nat × DT) :=
  match a with
  | .c v => [(len, .num (v.toNat / 2 ^ lo % 2 ^ len))]
  | _ => ((s.near [a]).findSome? fun
      | .fields b l => if b = a then (skip l lo).bind (upTo · len) else none
      | _ => none).getD [(len, .call "ext" 0 (DT.list [raw base a, .num lo, .num len]))]

def Net.elem (s : Net) (le : Nat → Nat → Bool) (cls : Nat) (l : List Node) : Option Poly :=
  (s.near l).findSome? fun
    | .elem c k q => if k = l ∧ le c cls then some q else none
    | _ => none

def Net.known (s : Net) (kind : Nat) (l : List Node) : Option DT :=
  (s.near l).findSome? fun
    | .data c k d => if c = kind ∧ k = l then some d else none
    | _ => none

/-- One or two words inside a number, from word j on -/
def Net.inside (s : Net) (l : List Node) : Option DT :=
  match l with
  | .n i :: r => if r.length ≤ 1 then (List.range 9).findSome? fun j => (s.near [.n (i - j)]).findSome? fun
      | .data 0 k d => if (k.drop j).take l.length = l then some (.call "ext" 0 (DT.list [d, .num (64 * j), .num (64 * l.length)])) else none
      | _ => none else none
  | _ => none

def Net.data (s : Net) (base : Nat → Nat) (kind : Nat) (l : List Node) : Option DT :=
  if kind = 0 then
    some (((constant l).map DT.num <|> s.known 0 (trim l) <|> s.inside l).getD (.call "join" 0 (DT.list (l.map (raw base)))))
  else s.known kind l

/-- An argument: a residue, or data. -/
def Net.arg (s : Net) (le : Nat → Nat → Bool) (base : Nat → Nat) (x : Nodes) : Arg → Option (Poly ⊕ DT)
  | .elem c pos => (s.elem le c (pick x pos)).map .inl
  | .data k pos => (s.data base k (pick x pos)).map .inr
  | .bits pos lo len => match s.cover base (x pos) lo len with
    | [f] => some (.inr f.2)
    | _ => some (.inr (.call "ext" 0 (DT.list [raw base (x pos), .num lo, .num len])))
  | .const n => some (.inr (.num n))

def result (name : String) (ds : List DT) (j : Nat) : DT := if name = "id" ∧ j < ds.length then ds.getD j .nil else .call name j (DT.list ds)

section
variable {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom)

def asData : Poly ⊕ DT → m DT
  | .inl q => getOf look q
  | .inr d => pure d

def Expr.sym (vs : List (Poly ⊕ DT)) (r : Nat → DT) : Expr → m Poly
  | .var i => match vs[i]? with | some (.inl q) => pure q | _ => failure
  | .cast j => castOf look back (r j)
  | .num n => pure (if n = 0 then [] else [(n, [])])
  | .add a b => do pure ((← a.sym vs r).add (← b.sym vs r))
  | .sub a b => do pure ((← a.sym vs r).sub (← b.sym vs r))
  | .mul a b => do Poly.mul look (← a.sym vs r) (← b.sym vs r)

def Out.fact (y : Nodes) (vs : List (Poly ⊕ DT)) (r : Nat → DT) : Out → m Fact
  | .elem c pos e => do pure (.elem c (pick y pos) (← e.sym look back vs r))
  | .data k pos j => pure (.data k (if k = 0 then trim (pick y pos) else pick y pos) (r j))
  | .fields pos l => pure (.fields (y pos) (l.map fun f => (f.1, r f.2)))

/-- A lane whose arguments are not known gives nothing. -/
def Net.lane (le : Nat → Nat → Bool) (base : Nat → Nat) (x y : Nodes) (s : Net) (L : Lane) : m Net :=
  match (if L.fixed.all fun e => x e.1 = .c e.2 then each (s.arg le base x) L.ins else none) with
  | none => pure s
  | some vs => do
    let ds ← if L.name = "" then pure [] else each (asData look) vs
    let fs ← each (Out.fact look back y vs (result L.name ds)) L.outs
    pure (fs.foldl Net.add { s with needs := if L.name = "" then s.needs else (L.name, ds) :: s.needs })

/-- A word of 15 bits is also one of 16. -/
def wider (n : Nat) : List (Nat × DT) → List (Nat × DT)
  | [(15, d)] => [(15 + n, d)]
  | _ => []

def Net.stmt (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat → Nat) (i : Nat) (s : Net) : Isa.Stmt → m Net
  | .app f args k => (means f).foldlM (Net.lane look back le base (nodesOf args) (from' i k)) s
  | .cat l => pure (if (l.map (·.len)).sum ≤ 64 then
      let f := l.flatMap fun x => s.cover base x.src x.lo x.len
      if (l.map (·.len)).sum = 15 then ((s.add (.fields (.n i) f)).add (.fields (.n i) (wider 1 f))).add (.fields (.n i) (wider 18 f)) else s.add (.fields (.n i) f)
    else s)
  | _ => pure s

def Net.body (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat → Nat) : List Isa.Stmt → Nat → Net → m Net
  | [], _, s => pure s
  | a :: r, i, s => do Net.body le means base r (i + a.width) (← s.stmt look back le means base i a)

def Given.fact : Given → m Fact
  | .elem c pos h => do pure (.elem c (pos.map .n) (← castOf look back (.inp h)))
  | .data k pos h => pure (.data k (pos.map .n) (.inp h))
  | .num c pos n => pure (.elem c (pos.map .n) (if n = 0 then [] else [(n, [])]))
  | .bytes pos h first count => pure (.fields (.n pos) ((List.range count).map fun j => (8, .call "items" (first + j) (DT.list [.inp h]))))

/-- The conditions met on the way, and the wanted groups of results. -/
def net (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat → Nat) (given : List Given) (f : Isa.Fn) (want : List Arg) : m (RTree DT) := do
  let gs ← each (Given.fact look back) given
  let s ← Net.body look back le means base f.body f.nIn (gs.foldl Net.add ⟨.nil, []⟩)
  match each (s.arg le base (nodesOf f.outs)) want with
  | none => failure
  | some vs => pure (.ret s.needs (← each (asData look) vs))

/-- The facts after the body, from facts on the inputs. -/
def Net.through (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat → Nat) (gs : List Fact) (needs : List (String × List DT)) (f : Isa.Fn) : m Net :=
  Net.body look back le means base f.body f.nIn (gs.foldl Net.add ⟨.nil, needs⟩)

def carried : Arg → Poly ⊕ DT → Option Fact
  | .elem c pos, .inl q => some (.elem c (pos.map .n) q)
  | .data k pos, .inr d => some (.data k (pos.map .n) d)
  | _, _ => none

/-- Runs over one state: the first inputs of a run are the results, but for the first, of the run before. -/
def flow (le : Nat → Nat → Bool) (tag : Nat → Nat → Nat) (carry : List Arg) : List Step → Nat → List Fact → List (String × List DT) → m (List (String × List DT) × List DT)
  | [], _, _, needs => pure (needs, [])
  | a :: r, j, gs, needs => do
    let s ← Net.through look back le a.means (tag j) gs needs a.f
    let y := nodesOf (a.f.outs.drop 1)
    match each (s.arg le (tag j) y) a.want with
    | none => failure
    | some vs => do
      let ds ← each (asData look) vs
      let t ← flow le tag carry r (j + 1) (carry.filterMap fun c => (s.arg le (tag j) y c).bind (carried c)) s.needs
      pure (t.1, ds ++ t.2)

def flowTree (le : Nat → Nat → Bool) (base : Nat) (given : List Given) (carry : List Arg) (steps : List Step) : m (RTree DT) := do
  let t ← flow look back le (fun j i => base + (j + steps.length * i)) carry steps 0 (← each (Given.fact look back) given) []
  pure (.ret t.1 t.2)
end

def atomsOf (run : (Atom → StateT Atoms Option Nat) → (Nat → StateT Atoms Option Atom) → StateT Atoms Option (RTree DT)) : Atoms :=
  ((run Atoms.enter Atoms.recall {}).map (·.2)).getD {}

@[noinline] unsafe def enterIn (r : IO.Ref Atoms) (a : Atom) : Option Nat := unsafeBaseIO <| r.modifyGet fun A => ((Atoms.enter a A).map fun x => (some x.1, x.2)).getD (none, A)
@[noinline] unsafe def recallIn (r : IO.Ref Atoms) (i : Nat) : Option Atom := unsafeBaseIO do return (← r.get).back i
unsafe def meet (expected : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Atoms := (unsafeIO do
  let r ← IO.mkRef {}
  let S := { ({} : Atoms).sig with mul := fun a b => do Poly.mul (enterIn r) (← a) (← b), cast := fun d => do castOf (enterIn r) (recallIn r) (← d), get := fun a => do getOf (enterIn r) (← a) }
  if let .more ← IO.lazyPure fun _ => expected S then return {}
  r.get).toOption.getD {}
/-- The unknowns of what is expected (a search) -/
@[implemented_by meet] opaque met (expected : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Atoms := {}

/-- After those of A; twice one of them is no new one (a search). -/
def atomsAfter (A : Atoms) (run : (Atom → StateT Atoms Option Nat) → (Nat → StateT Atoms Option Atom) → StateT Atoms Option (RTree DT)) : Atoms :=
  let enter (a : Atom) : StateT Atoms Option Nat := match a with
    | .poly p => if (A.look a).isNone && p.length > 1 && p.half.any fun q => (A.look (.poly q)).isSome then failure else Atoms.enter a
    | _ => Atoms.enter a
  ((run enter Atoms.recall A).map (·.2)).getD A

def netCheck (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat) (given : List Given) (f : Isa.Fn) (want : List Arg)
    (free : String → Bool) (expected : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Bool :=
  Isa.foundOk (fun _ => atomsAfter (met expected) fun look back => net look back le means (base + ·) given f want) fun A =>
  Isa.wfBody f.nIn f.body && given.all (fun g => g.below f.nIn && g.input < base) && A.ordered &&
    (net A.look A.back le means (base + ·) given f want).any (fits free [] (expected A.sig))

/-- k: the words of the state -/
def flowCheck (le : Nat → Nat → Bool) (base k : Nat) (given : List Given) (carry : List Arg) (steps : List Step)
    (free : String → Bool) (expected : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Bool :=
  Isa.foundOk (fun _ => atomsOf fun look back => flowTree look back le base given carry steps) fun A =>
  steps.all (fun a => Isa.wfBody a.f.nIn a.f.body && k ≤ a.f.nIn) && given.all (fun g => g.below k && g.input < base) && carry.all (·.under k) &&
    A.ordered && (flowTree A.look A.back le base given carry steps).any (fits free [] (expected A.sig))

/-! ## Refusals: only LOAD, CHECK, STORE and END count -/

def loaded (h n : Nat) : DT := .call "load" 0 (DT.list ((List.range n).map fun j => .call "items" j (DT.list [.inp h])))

/-- The checks that a mask has passed through. -/
def chain : DT → Option (List (DT × DT))
  | .num 18446744073709551615 => some []
  | .call "check" 0 (.cons ok (.cons a (.cons m .nil))) => (chain ok).map ((a, m) :: ·)
  | _ => none

def refused (x : DT × DT) : RTree DT → Bool
  | .ret needs (.call "status" 0 (.cons ok .nil) :: rest) =>
    needs.all (fun a => a.1 == "load" || a.1 == "check" || match a with
      | ("store", [k, _, _]) | ("status", [k]) => (chain k).isSome
      | _ => false) &&
    (chain ok).any (·.contains x) && rest.all fun
      | .call "store" j (.cons k (.cons _ (.cons (.num n) .nil))) => (chain k).any (·.contains x) && j < n
      | _ => false
  | _ => false

def refuseCheck (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat) (given : List Given) (f : Isa.Fn) (want : List Arg) (x : DT × DT) : Bool :=
  let few g := (means g).filter fun L => ["load", "check", "store", "status"].contains L.name
  Isa.foundOk (fun _ => atomsOf fun look back => net look back le few (base + ·) given f want) fun A =>
  Isa.wfBody f.nIn f.body && given.all (fun g => g.below f.nIn && g.input < base) && A.ordered &&
    (net A.look A.back le few (base + ·) given f want).any (refused x)

def loadedAt (h n i : Nat) : DT := .call "load" 0 (DT.list ((List.range n).map fun j => .call "items" (n * i + j) (DT.list [.inp h])))
/-- refused for each of xs, with one mask for all bytes -/
def refusedAll (xs : List (DT × DT)) : RTree DT → Bool
  | .ret needs (.call "status" 0 (.cons ok .nil) :: rest) =>
    refused (xs.headD default) (.ret needs [.call "status" 0 (.cons ok .nil)]) && (chain ok).any (fun l => xs.all l.contains) && rest.all fun
      | .call "store" j (.cons k (.cons _ (.cons (.num n) .nil))) => k == ok && j < n
      | _ => false
  | _ => false
/-- refuseCheck for each of xs -/
def refuseAll (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat) (given : List Given) (f : Isa.Fn) (want : List Arg) (xs : List (DT × DT)) : Bool :=
  let few g := (means g).filter fun L => ["load", "check", "store", "status"].contains L.name
  Isa.foundOk (fun _ => atomsOf fun look back => net look back le few (base + ·) given f want) fun A =>
  Isa.wfBody f.nIn f.body && given.all (fun g => g.below f.nIn && g.input < base) && A.ordered &&
    (net A.look A.back le few (base + ·) given f want).any (refusedAll xs)

end NistP.Small
