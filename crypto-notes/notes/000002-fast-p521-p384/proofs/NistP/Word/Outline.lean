import NistP.Word.Norm
import NistP.Word.Embed
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Cutting a long function into stages

A stage is a function whose statements occur, renamed, among those of the long function.
`sitesOf` checks such occurrences; `outline` finds the stages for given sets of statements (it is not trusted).
-/
namespace NistP.Word
open Isa Isa.Sym

/-- Stage `id` at the arguments `ins`; `pos` has the first node, in the long function, of each of its statements. -/
structure Occ where
  id : Nat
  ins : List Atom
  pos : List Nat
  deriving DecidableEq, Repr, Inhabited

def ren (ρ : Trie Atom) : Atom → Atom
  | .c v => .c v
  | .n i => (ρ.get i).getD (.c 0)

def renStmt (ρ : Trie Atom) : Stmt → Stmt
  | .op o a b c => .op o (ren ρ a) (ren ρ b) (ren ρ c)
  | .cat l => .cat (l.map fun s => ⟨ren ρ s.src, s.lo, s.len⟩)
  | .sel x alts => .sel (ren ρ x) (alts.map (ren ρ))
  | .app f args k => .app f (args.map (ren ρ)) k
  | .assert a => .assert (ren ρ a)

def setAtoms (ρ : Trie Atom) : Nat → List Atom → Trie Atom
  | _, [] => ρ
  | i, a :: r => setAtoms (ρ.set i a) (i + 1) r

def setRun (ρ : Trie Atom) : Nat → Nat → Nat → Trie Atom
  | _, _, 0 => ρ
  | i, x, k + 1 => setRun (ρ.set i (.n x)) (i + 1) (x + 1) k

def mkRen (ρ : Trie Atom) : Nat → List Stmt → List Nat → Trie Atom
  | i, s :: r, x :: p => mkRen (setRun ρ i x s.width) (i + s.width) r p
  | _, _, _ => ρ

def runIs (ρ : Trie Atom) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, x, k + 1 => ren ρ (.n i) == .n x && runIs ρ (i + 1) (x + 1) k

/-- The statements of the long function by their first node. -/
def stmtTrie : List Stmt → Nat → Trie Stmt → Trie Stmt
  | [], _, t => t
  | s :: r, i, t => stmtTrie r (i + s.width) (t.set i s)

def occurs (g : Trie Stmt) (ρ : Trie Atom) : Nat → List Stmt → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, s :: r, x :: p => g.get x == some (renStmt ρ s) && runIs ρ i x s.width && occurs g ρ (i + s.width) r p

/-- The arguments and results of an occurrence. -/
def siteOf (g : Trie Stmt) (stages : List Fn) (o : Occ) : Option (Nat × List Atom × List Atom) :=
  match stages[o.id]? with
  | none => none
  | some u =>
    let ρ := mkRen (setAtoms .nil 0 o.ins) u.nIn u.body o.pos
    bif occurs g ρ u.nIn u.body o.pos then
      some (o.id, (List.range u.nIn).map (fun j => ren ρ (.n j)), u.outs.map (ren ρ))
    else none

def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: r => (allSome r).map (a :: ·)

def sitesOf (g : Fn) (stages : List Fn) (l : List Occ) : Option (List (Nat × List Atom × List Atom)) :=
  bif stages.all Fn.wf then allSome (l.map (siteOf (stmtTrie g.body g.nIn .nil) stages)) else none

/-! ## Finding the stages -/

deriving instance Hashable for Op
instance : Hashable W := ⟨fun v => hash v.toNat⟩
deriving instance Hashable for Atom, Slice, Stmt

def mapAtomsM {m : Type → Type} [Monad m] (f : Atom → m Atom) : Stmt → m Stmt
  | .op o a b c => do pure (.op o (← f a) (← f b) (← f c))
  | .cat l => .cat <$> l.mapM fun s => do pure ⟨← f s.src, s.lo, s.len⟩
  | .sel x alts => do pure (.sel (← f x) (← alts.mapM f))
  | .app g args k => do pure (.app g (← args.mapM f) k)
  | .assert a => .assert <$> f a

/-- `sites`: for each occurrence a class (occurrences of different classes never share a stage) and the ranges
`[a, b)` of numbers of statements of `g` that form it (a statement may belong to several).  Occurrences of one
class and shape share a stage.  Its inputs are the atoms from outside, but for constants that all its
occurrences share; its results are the nodes that are inputs of some occurrence or results of `g`. -/
def outline (g : Fn) (sites : List (Nat × List (Nat × Nat))) : List Fn × List Occ := Id.run do
  let body := g.body.toArray
  let mut first : Array Nat := #[]
  let mut i := g.nIn
  for s in body do
    first := first.push i
    i := i + s.width
  let big := 1000000000
  -- the shape: every use of an outside atom is a slot of its own, `big + slot`; inner nodes count from 0
  let mut groups : Array (List Stmt × Array (Array Atom × List Nat × Nat)) := #[]
  let mut index : Std.HashMap (Nat × List Stmt) Nat := {}
  let mut used : Std.HashSet Nat := {}
  for a in g.outs do
    if let .n k := a then used := used.insert k
  let mut number := 0
  for (cls, ranges) in sites do
    let mut inner : Std.HashMap Nat Nat := {}
    let mut slots : Array Atom := #[]
    let mut shape : Array Stmt := #[]
    let mut pos : Array Nat := #[]
    let mut next := 0
    for (a, b) in ranges do
      for j in [a:b] do
        let s := body[j]!
        if s.width = 0 then continue
        let look : Atom → StateM (Array Atom) Atom := fun x =>
          match (match x with | .n k => inner[k]? | _ => none) with
          | some d => pure (.n d)
          | none => modifyGet fun sl => (.n (big + sl.size), sl.push x)
        let (s', sl) := (mapAtomsM look s).run slots
        slots := sl
        shape := shape.push s'
        pos := pos.push first[j]!
        for d in [0:s.width] do inner := inner.insert (first[j]! + d) (next + d)
        next := next + s.width
    for a in slots do
      if let .n k := a then used := used.insert k
    let key := (cls, shape.toList)
    match index[key]? with
    | some k => groups := groups.modify k fun (sh, l) => (sh, l.push (slots, pos.toList, number))
    | none =>
      index := index.insert key groups.size
      groups := groups.push (shape.toList, #[(slots, pos.toList, number)])
    number := number + 1
  let mut stages : Array Fn := #[]
  let mut occs : Array Occ := Array.replicate number default
  for (shape, insts) in groups do
    let n := insts[0]!.1.size
    let mut cols : Std.HashMap (List Atom) Nat := {}
    let mut reps : Array Nat := #[]
    let mut slot : Array Atom := #[]
    for j in [0:n] do
      let col := insts.toList.map (·.1[j]!)
      match col.head!, col.all (· == col.head!) with
      | .c v, true => slot := slot.push (.c v)
      | _, _ =>
        match cols[col]? with
        | some k => slot := slot.push (.n k)
        | none =>
          cols := cols.insert col reps.size
          slot := slot.push (.n reps.size)
          reps := reps.push j
    let nIn := reps.size
    let fix : Atom → Id Atom := fun
      | .n k => if k ≥ big then slot[k - big]! else .n (nIn + k)
      | a => a
    let mut outs : Array Atom := #[]
    let mut d := 0
    let poss := insts.map (·.2.1.toArray)
    let mut t := 0
    for s in shape do
      for e in [0:s.width] do
        if poss.any (fun p => used.contains (p[t]! + e)) then outs := outs.push (.n (nIn + d + e))
      d := d + s.width
      t := t + 1
    for (sl, pos, num) in insts do
      occs := occs.set! num ⟨stages.size, (reps.map (sl[·]!)).toList, pos⟩
    stages := stages.push ⟨nIn, shape.map (mapAtomsM fix), outs.toList⟩
  return (stages.toList, occs.toList)

end NistP.Word
