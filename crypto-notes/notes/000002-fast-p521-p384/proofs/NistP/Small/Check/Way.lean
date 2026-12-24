import NistP.Edge.Sym.Path
/-! # The statements that a path has made, newest first, and checks that look at a few of them (not trusted: Small/Way.lean) -/
namespace NistP.Small
open Isa Isa.Sym NistP.Word NistP.Edge.Sym

abbrev Rev := List (Nat × Stmt)

def below (k : Nat) : List Atom → Bool
  | [] => true
  | .c _ :: r => below k r
  | .n i :: r => bif Nat.blt i k then below k r else false

/-- The statement uses earlier nodes only and assumes nothing. -/
def fineAt : Nat × Stmt → Bool
  | (_, .assert _) => false
  | (i, s) => below i s.atoms
def fineN : Rev → Nat → Bool
  | _, 0 => true
  | [], _ => true
  | e :: r, m + 1 => bif fineAt e then fineN r m else false

/-- The tested words and the results as atoms, if the only faults are those of straying from the path. -/
def closeOut (π : List Bool) (outs : List SV) (s : S) : Option (List Atom × Bld) := do
  let tests := s.tests.reverse
  guard (Nat.beq tests.length π.length)
  let (_, b) ← (do check (← same s.fault (← strays (tests.zip π) (cst 0))) : BM Unit) s.b
  let (l, b) ← toAtoms (tests ++ outs) b
  guard (below b.next l)
  pure (l, b)

/-! ## A small function that is found again among the statements -/

/-- Places of a list: runs of nodes and single atoms -/
inductive Rope where
  | leaf (lo : Nat) (a : Atom) | split (p : Nat) (l r : Rope)
  deriving Inhabited
def shifted (d : Nat) : Atom → Atom
  | .n i => .n (i + d)
  | a => a
def Rope.get : Rope → Nat → Atom
  | .leaf lo a, p => shifted (p - lo) a
  | .split q l r, p => bif Nat.blt p q then l.get p else r.get p
def eat (a : Atom) : Nat → Nat → List Atom → Option (List Atom)
  | 0, _, l => some l
  | k + 1, d, b :: l => bif (shifted d a).same b then eat a k (d + 1) l else none
  | _, _, [] => none
/-- The list begins with the places from lo to hi; the rest. -/
def Rope.eats : Rope → Nat → Nat → List Atom → Option (List Atom)
  | .leaf lo a, lo', hi, l => bif Nat.beq lo lo' && Nat.ble lo hi then eat a (hi - lo) 0 l else none
  | .split q a b, lo, hi, l => bif Nat.ble lo q && Nat.ble q hi then (a.eats lo q l).bind (b.eats q hi) else none
def Rope.over (r : Rope) (n : Nat) (l : List Atom) (p : Nat) : Atom := bif Nat.blt p n then r.get p else l.getD p (.c 0)

/-- The atoms for which the nodes of the small function stand -/
abbrev Back := Rope
def Back.at (β : Back) (j : Nat) : Atom := β.get j
def Back.atom (β : Back) : Atom → Atom
  | .n j => β.at j
  | a => a
def Back.atoms (β : Back) : List Atom → List Atom → Bool
  | [], [] => true
  | a :: l, b :: r => bif (β.atom a).same b then β.atoms l r else false
  | _, _ => false
def Back.slices (β : Back) : List Slice → List Slice → Bool
  | [], [] => true
  | a :: l, b :: r => bif (β.atom a.src).same b.src && Nat.beq a.lo b.lo && Nat.beq a.len b.len then β.slices l r else false
  | _, _ => false
def Back.stmt (β : Back) : Stmt → Stmt → Bool
  | .op o a b c, .op o' a' b' c' => decide (o = o') && β.atoms [a, b, c] [a', b', c']
  | .cat l, .cat r => β.slices l r
  | .sel x l, .sel y r => β.atoms (x :: l) (y :: r)
  | .app f l k, .app g r m => Nat.beq f g && Nat.beq k m && β.atoms l r
  | _, _ => false
def Back.run (β : Back) (j i : Nat) : Nat → Bool
  | 0 => true
  | w + 1 => bif (β.at (j + w)).same (.n (i + w)) then β.run j i w else false

/-- The statements l, newest first and ending before node j, are those of r at the distances d. -/
def Back.body (β : Back) : List Stmt → Nat → List Nat → Rev → Bool
  | [], _, _, _ => true
  | t :: l, j, d :: ds, r =>
    match r.drop d with
    | (i, s) :: r => bif β.stmt t s && Nat.ble t.width j && β.run (j - t.width) i t.width then β.body l (j - t.width) ds r else false
    | [] => false
  | _, _, [], _ => false

/-- What the results are: those of function f on args (on the inputs, if there are none), the number in these bytes of the inputs, or a number. -/
inductive Kind where
  | call (f : Nat) (args : Option (List Atom)) | load (bytes : List (Nat × Nat)) | const (words : List W)
  deriving Inhabited

/-- Statements (newest first) on n inputs, with nodes below top. -/
structure Law where
  n : Nat
  top : Nat
  body : List Stmt
  outs : List Atom
  kind : Kind
  deriving Inhabited

def Law.fn (L : Law) : Fn := ⟨L.n, L.body.reverse, L.outs⟩
def Law.formed (L : Law) : Bool := L.top == L.n + (L.body.map (·.width)).sum && wfBody L.n L.body.reverse && below L.top L.outs
def Law.calls (L : Law) (T : Trie Fn) (d f : Nat) (args : List Atom) : Bool :=
  below L.n args && sameFn T d L.fn ⟨L.n, [] ++ [.app f args L.outs.length], (List.range L.outs.length).map fun j => .n (L.n + j)⟩

/-- Two calls on the inputs and nodes of the statements give the same. -/
structure Pair where
  n : Nat
  top : Nat
  body : List Stmt
  f : Nat
  a : List Atom
  g : Nat
  b : List Atom
  k : Nat
  deriving Inhabited

def Pair.side (L : Pair) (f : Nat) (a : List Atom) : Fn := ⟨L.n, L.body.reverse ++ [.app f a L.k], (List.range L.k).map fun j => .n (L.top + j)⟩
def Pair.ok (T : Trie Fn) (d : Nat) (L : Pair) : Bool :=
  L.top == L.n + (L.body.map (·.width)).sum && wfBody L.n L.body.reverse && below L.top L.a && below L.top L.b && sameFn T d (L.side L.f L.a) (L.side L.g L.b)

/-- The statements up to every k-th, counted from the newest -/
def every (k : Nat) : Rev → Nat → Nat → Trie Rev → Trie Rev
  | [], _, _, t => t
  | e :: r, 0, j, t => every k r k (j + 1) (t.set j (e :: r))
  | _ :: r, c + 1, j, t => every k r c j t

/-- More entries, from number k on -/
def adding {α : Type} (t : Trie α) (k : Nat) : List α → Trie α
  | [] => t
  | a :: l => adding (t.set k a) (k + 1) l

/-- A call on nodes of a function -/
structure Ask where
  f : Nat
  args : List Atom
  width : Nat
  deriving Inhabited

/-- The law, the way back, the part of the statements and the distances in it -/
structure Use where
  law : Nat
  β : Back
  part : Nat
  ds : List Nat
  deriving Inhabited
def Use.ok (laws : Trie Pair) (parts : Trie Rev) (x : Ask × Ask) (h : Use) : Bool :=
  match laws.get h.law with
  | some L => Nat.beq L.f x.1.f && Nat.beq L.g x.2.f && Nat.beq L.k x.1.width && Nat.beq L.k x.2.width && h.β.atoms L.a x.1.args && h.β.atoms L.b x.2.args &&
      h.β.body L.body L.top h.ds ((parts.get h.part).getD [])
  | none => false
def usesOk (laws : Trie Pair) (parts : Trie Rev) : List (Ask × Ask) → List Use → Bool
  | [], _ => true
  | x :: l, h :: r => h.ok laws parts x && usesOk laws parts l r
  | _, [] => false

/-! ## Paths with what they test -/

structure Way where
  π : List Bool
  tests : List SV
  outs : List Atom
  base : Nat
  rev : Rev
  deriving Inhabited
def Way.fn (w : Way) : Fn := ⟨w.base, (w.rev.map (·.2)).reverse, w.outs⟩

/-- The way, by running the executor with a step bound (for tests) -/
def runWay (P : Edge.Program) (rules : List Rule) (sums : List Sum) (u : Sum) (π : List Bool) : Option Way := do
  let (ins, o, s) ← whole (pathEnv P rules sums u π) u 1000000
  let (l, b) ← closeOut π o s
  guard (ins == nodesFrom 0 b.base && fineN b.rev b.rev.length)
  pure ⟨π, s.tests.reverse, l, b.base, b.rev⟩
def runWays {H : Type} (P : Edge.Program) (rules : List Rule) (sums : List Sum) (u : Sum) (l : List (List (List Bool))) (search : List Way → H) (check : List Way → H → Bool) : Bool :=
  l.any fun πs => let ws := πs.filterMap (runWay P rules sums u); ws.length == πs.length && check ws (search ws)

/-- The node may depend on the first k inputs; t has a bit for each node from base on. -/
def dirty (k base t : Nat) : Atom → Bool
  | .c _ => false
  | .n i => bif Nat.blt i base then Nat.blt i k else Nat.beq (Nat.land (Nat.shiftRight t (i - base)) 1) 1
def anyDirty (k base t : Nat) : List Atom → Bool
  | [] => false
  | a :: r => bif dirty k base t a then true else anyDirty k base t r
def spread (k base t : Nat) (e : Nat × Stmt) : Nat :=
  bif anyDirty k base t e.2.atoms then Nat.lor t (Nat.shiftLeft (2 ^ e.2.width - 1) (e.1 - base)) else t
def taint (k base : Nat) (r : Rev) : Nat := r.reverse.foldl (spread k base) 0

def sources : SV → List Atom
  | .n i => [.n i]
  | .cat l => l.map (·.src)
  | .lazy _ a b c => (a ++ b ++ c).map (·.src)
  | _ => []
def nextOf (base : Nat) : Rev → Nat
  | [] => base
  | e :: _ => e.1 + e.2.width
def sameRev : Rev → Rev → Bool
  | [], [] => true
  | a :: l, b :: r => bif Nat.beq a.1 b.1 && a.2.same b.2 then sameRev l r else false
  | _, _ => false
def lastWord (l : List Atom) : Option W := match l.getLast? with | some (.c v) => some v | _ => none
def cleanBut (k base t : Nat) (but : Nat → Bool) : List Atom → Nat → Bool
  | a :: b :: r, j => bif but j || !dirty k base t a then cleanBut k base t but (b :: r) (j + 1) else false
  | _, _ => true

/-- Ways by their numbers; two sides have the same statements but for the newest i and j. -/
inductive Fan where
  | leaf (w : Nat) | fork (i j : Nat) (a b : Fan)
  deriving Inhabited
def Fan.isLeaf : Fan → Bool | .leaf _ => true | _ => false

/-- The ways make a whole tree.  A test is free of the first k inputs, or the last one before two constant statuses that differ.  The result stands for the tests of π. -/
def fanned (ws : List (Way × Nat)) (k first : Nat) (but : Nat → Bool) (more : Way → Bool) : Fan → List Bool → Option (Way × Nat)
  | .leaf n, π => ws[n]?.filter fun x => x.1.π == π && π.length < x.1.outs.length && more x.1 && cleanBut k x.1.base x.2 but (x.1.outs.drop (π.length + first)) 0
  | .fork i j s t, π => (fanned ws k first but more s (π ++ [true])).bind fun a => (fanned ws k first but more t (π ++ [false])).bind fun b =>
    let l := a.1.tests.take (π.length + 1)
    bif l == b.1.tests.take (π.length + 1) && Nat.beq a.1.base b.1.base && sameRev (a.1.rev.drop i) (b.1.rev.drop j) && below (nextOf a.1.base (a.1.rev.drop i)) (l.flatMap sources) &&
      (!anyDirty k a.1.base a.2 (sources (l.getD π.length .poison)) || s.isLeaf && t.isLeaf && (lastWord a.1.outs).isSome && (lastWord b.1.outs).isSome && lastWord a.1.outs != lastWord b.1.outs)
    then some a else none
def fans (k first : Nat) (but : Nat → Bool) (more : Way → Bool) (ws : List Way) (h : Fan) : Bool :=
  (fanned (ws.map fun w => (w, taint k w.base w.rev)) k first but more h []).isSome

/-- Result j is the lowest bytes of input first + j; the status is 1. -/
def bytesBefore (w : Way) (first : Nat) : Nat → Nat → List Atom → Bool
  | 0, _, l => l == [.c 1]
  | c + 1, j, .n i :: l => Nat.blt (first + j / 8) w.base && (Nat.beq i (first + j / 8) && Nat.ble 7 c || w.rev.any fun e => Nat.beq e.1 i && e.2.same (.cat [⟨.n (first + j / 8), 0, 8 * min 8 (c + 1)⟩])) &&
      bytesBefore w first (c - 7) (j + 8) l
  | _, _, _ => false
termination_by structural _ _ l => l

/-- The status is 1, and the results that keep lists are these inputs or constants. -/
def keeps (keep : List (Nat × Atom)) (ws : List Way) (h : Rope × Nat) : Bool :=
  ws.any fun w => w.π.isEmpty && (h.1.eats 0 h.2 w.outs).isSome && lastWord w.outs == some 1 && keep.all fun e => (h.1.over h.2 w.outs e.1).same e.2 && below w.base [e.2]

end NistP.Small
