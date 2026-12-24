import NistP.Word.Norm
/-!
# Functions that differ in the order of sums

Chains of additions are written again in the order of a key, which depends on the shape of each term only.  Not trusted: Small/Sums.lean.
-/
namespace NistP.Small.Sums
open Isa Isa.Sym NistP.Word

/-- A key and a node -/
abbrev Term := Nat × Atom
/-- The next node, and the statements so far with their nodes, the last first -/
abbrev New := Nat × List (Nat × Stmt)

def mix (x : Nat) : Nat := (x * x + 3 * x + 7) % 0x1fffffffffffffff

def insert (t : Term) : List Term → List Term
  | [] => [t]
  | u :: r => bif Nat.ble t.1 u.1 then t :: u :: r else u :: insert t r
def merge (a : List Term) : List Term → List Term
  | [] => a
  | t :: r => merge (insert t a) r

def chain (t : Term) (b : New) : List Term → Term × New
  | [] => (t, b)
  | u :: r => chain (mix (t.1 + 5 * u.1), .n b.1) (b.1 + 1, (b.1, .op .add t.2 u.2 (.c 0)) :: b.2) r
/-- The sum as a node -/
def total (b : New) : List Term → Term × New
  | [] => ((0, .c 0), b)
  | t :: r => chain t b r

/-- The terms of an old node; k inputs -/
def terms (k : Nat) (m : Trie (List Term)) : Atom → List Term
  | .c v => [(mix v.toNat, .c v)]
  | .n j => bif Nat.blt j k then [(mix (mix (j + 11)), .n j)] else (m.get j).getD []

def totals (k : Nat) (m : Trie (List Term)) : List Atom → New → List Term × New
  | [], b => ([], b)
  | a :: r, b => let x := total b (terms k m a); let y := totals k m r x.2; (x.1 :: y.1, y.2)

def slices : List Slice → List Term → List Slice
  | s :: r, t :: l => ⟨t.2, s.lo, s.len⟩ :: slices r l
  | _, _ => []

/-- The statement on other nodes, with its key.  The first two operands count alike, since a simplifier may have them change places. -/
def onto : Stmt → List Term → Nat × Stmt
  | .op o .., [a, b, c] => (mix (o.ctorIdx + mix a.1 + mix b.1 + 3 * c.1), .op o a.2 b.2 c.2)
  | .cat s, l => ((s.zip l).foldl (fun h x => mix (h + x.2.1 + 67 * x.1.lo + x.1.len)) 1, .cat (slices s l))
  | .sel .., x :: l => (l.foldl (fun h u => mix (h + u.1)) x.1, .sel x.2 (l.map (·.2)))
  | .app f _ k, l => (l.foldl (fun h u => mix (h + u.1)) f, .app f (l.map (·.2)) k)
  | s, _ => (0, s)

def results (key i n : Nat) (m : Trie (List Term)) : Nat → Trie (List Term)
  | 0 => m
  | j + 1 => (results key i n m j).set (i + j) [(mix (key + j), .n (n + j))]

def step (k : Nat) (x : Nat × Trie (List Term) × New) : Stmt → Nat × Trie (List Term) × New
  | .op .add a b _ => (x.1 + 1, x.2.1.set x.1 (merge (terms k x.2.1 a) (terms k x.2.1 b)), x.2.2)
  | .assert _ => x
  | s =>
    let y := totals k x.2.1 s.atoms x.2.2
    let z := onto s y.1
    (x.1 + s.width, results z.1 x.1 y.2.1 x.2.1 s.width, y.2.1 + s.width, (y.2.1, z.2) :: y.2.2)

def inTurn : Nat → List (Nat × Stmt) → Bool
  | _, [] => true
  | i, e :: r => Nat.beq e.1 i && inTurn (i + e.2.width) r

def sorted (f : Fn) : Option Fn :=
  let x := f.body.foldl (step f.nIn) (f.nIn, .nil, f.nIn, [])
  let y := totals f.nIn x.2.1 f.outs x.2.2
  let l := y.2.2.reverse
  bif wfBody f.nIn f.body && f.outs.all (·.lt x.1) && inTurn f.nIn l && wfBody f.nIn (l.map (·.2)) then some ⟨f.nIn, l.map (·.2), y.1.map (·.2)⟩ else none

end Sums
open Isa Isa.Sym NistP.Word

/-- As sameFn, whatever the order of sums -/
def sameSums (t : Trie Fn) (d : Nat) (f g : Fn) : Bool :=
  match (flatten t d f).bind Sums.sorted, (flatten t d g).bind Sums.sorted with
  | some a, some b => sameFn .nil 0 a b
  | _, _ => false

/-- The cheaper check first -/
def alike (t : Trie Fn) (d : Nat) (f g : Fn) : Bool := sameFn t d f g || sameSums t d f g

end NistP.Small
