import NistP.GoSmall.Check.Trios
/-! # The pieces of the units of words384 (not trusted) -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- Steps on elements: the number of a function (mul, mulAdd, sqr, add, sub), and of its operands.  The first n elements are given. -/
abbrev Steps := List (Nat × List Nat)
/-- On the words from ‘first’ on. -/
def Steps.fn (l : Steps) (first n : Nat) (outs : List Nat) : Fn :=
  let six (i : Nat) := (List.range 6).map fun k => Atom.n (first + 6 * i + k)
  ⟨first + 6 * n, l.map fun s => .app s.1 (s.2.flatMap six) 6, outs.flatMap six⟩

def cells (b j : Nat) : List Place := (List.range 6).map fun k => .cell (2 + b) (j + k)
def line (entry : Nat) (exit : Val) : Seg := { entry, exit, limbs := 1, stride := 0, below := 3, stack := 1, kept := framed }
def fv (r : Nat) : Place := .reg (Loc.v r 0)
def op (k : Op) (a b : Atom) : Stmt := .op k a b (.c 0)
/-- Node i less one, as node n, and whether it is zero, as node n + 1. -/
def less (i n : Nat) : List Stmt := [op .sub (.n i) (.c 1), op .eqz (.n n) (.c 0), op .ltu (.n (n + 1)) (.c 1)]

/-- The places in the code: the entry, the head of the loop, and its end. -/
structure At where
  (entry turn tail : Nat)
def At.find (p : Program) (u : String) (stores : Nat) : At := ⟨entryOf p u, label p u 0, (calls p u).getLastD 0 + stores⟩

def enter (a : At) (args : Nat) (outs : List Place) (control : Fn) : Seg :=
  { line a.entry (.code a.turn) with
    saves := true, stack := args + 2, given := [(sp, .ptr 0 32)], nums := (List.range args).map fun i => .cell 0 (5 + i), more := [x 29, x 30], outs, control
    left := [(sp, .ptr 0 16), (.cell 0 1, .inp args), (.cell 0 2, .inp (args + 1))], kept := steady }
def leave (a : At) (count : Place) (more : List Place) : Seg :=
  { line a.tail (.inp 1) with
    given := [(sp, .ptr 0 16)], nums := [count, .cell 0 2], more := .cell 0 1 :: more, path := [false], control := ⟨2, less 0 2 ++ [op .eqz (.n 4) (.c 0)], [.n 5]⟩
    left := [(sp, .ptr 0 32), (x 29, .inp 2), (x 30, .inp 1)], kept := steady }

/-- A unit on runs has one operand, two, or two of which the second starts again. -/
inductive Way where
  | one | two | round
  deriving DecidableEq
def Way.regs : Way → List Place
  | .one => [x 0, x 1, x 3] | .two => [x 0, x 1, x 2, x 3] | .round => [x 0, x 1, x 2, x 3, fv 0, fv 1]
def Way.enter (w : Way) (a : At) : Seg := match w with
  | .one => Arm.enter a 3 w.regs ⟨3, [], [.n 0, .n 1, .n 2]⟩
  | .two => Arm.enter a 4 w.regs ⟨4, [], [.n 0, .n 1, .n 2, .n 3]⟩
  | .round => Arm.enter a 5 w.regs ⟨5, [op .mul (.n 4) (.c 48), op .add (.n 2) (.n 5)], [.n 0, .n 1, .n 2, .n 3, .n 2, .n 6]⟩
def Way.again (w : Way) (a : At) : Seg :=
  let on (i : Nat) := op .add (.n i) (.c 48)
  { line a.tail (.code a.turn) with
    nums := w.regs, outs := w.regs, path := [true]
    control := match w with
      | .one => ⟨3, [on 0, on 1] ++ less 2 5, [.n 3, .n 4, .n 5, .n 7]⟩
      | .two => ⟨4, [on 0, on 1, on 2] ++ less 3 7, [.n 4, .n 5, .n 6, .n 7, .n 9]⟩
      | .round => ⟨6, [on 0, on 1, on 2, op .sub (.n 8) (.n 5), .op .mux (.n 9) (.n 8) (.n 4)] ++ less 3 11, [.n 6, .n 7, .n 10, .n 11, .n 4, .n 5, .n 13]⟩ }
/-- A turn: d is base 0, and a and b are bases of their own or d. -/
def Way.turn (w : Way) (a : At) (fn : Nat) (onA onB : Bool) : Seg :=
  let (i, j) := (if onA then 0 else 1, if onB then 0 else 2)
  let bases := ([0, i] ++ if w = .one then [] else [j]).eraseDups
  let held := [(x 0, .ptr 2 0), (x 1, .ptr (2 + i) 0)] ++ if w = .one then [] else [(x 2, .ptr (2 + j) 0)]
  { line a.turn (.code a.tail) with
    wins := bases.map fun i => ⟨i, 0, 6, i = 0⟩, given := held, left := held, kept := A64.xLoc 3 :: Loc.v 0 0 :: Loc.v 1 0 :: framed
    ends := cells 0 0, program := Steps.fn [(fn, bases.idxOf i :: if w = .one then [] else [bases.idxOf j])] 0 bases.length [bases.length] }
def Way.segs (w : Way) (fn : Nat) (a : At) : List Seg :=
  [w.enter a, w.again a, leave a (x 3) (w.regs.erase (x 3)), w.turn a fn false false, w.turn a fn false true, w.turn a fn true false, w.turn a fn true true]

/-- w e G tt s eta t H -/
def doubling : Steps := [(4, [7, 4]), (4, [8, 6]), (2, [6]), (0, [4, 9]), (2, [8]), (2, [9]), (4, [11, 12]), (0, [11, 13]), (0, [10, 14]), (2, [14]), (0, [5, 14])]
def doubleTurn (a : At) : Seg :=
  { line a.turn (.code a.tail) with
    wins := [⟨0, 0, 48, true⟩], given := [(x 3, .ptr 2 288)], more := [x 0], left := [(x 3, .ptr 2 288), (fv 0, .inp 0)]
    ends := [24, 30, 36, 42].flatMap (cells 0), program := doubling.fn 1 8 [15, 18, 17, 16] }
def doubleAgain (a : At) : Seg :=
  { line a.tail (.code a.turn) with nums := [fv 0], outs := [x 0], path := [true], kept := A64.xLoc 3 :: framed, control := ⟨1, less 0 1, [.n 1, .n 3]⟩ }
def doubleSegs (a : At) : List Seg := [enter a 2 [x 3, x 0] ⟨2, [op .add (.n 0) (.c 288)], [.n 2, .n 1]⟩, doubleAgain a, leave a (fv 0) [], doubleTurn a]

/-- X Y z e h m hh E EE EEE d k j, x and y -/
def stepping : Steps :=
  [(0, [13, 2]), (4, [15, 0]), (0, [14, 3]), (4, [17, 1]), (3, [1, 1]), (2, [16]), (3, [20, 20]), (3, [0, 0]), (3, [22, 0]), (3, [23, 16]), (0, [19, 16]), (0, [24, 21]),
   (2, [18]), (4, [27, 26]), (4, [28, 26]), (0, [25, 21]), (2, [29]), (1, [18, 29, 30]), (0, [31, 29]), (0, [2, 31]), (3, [30, 32]), (3, [32, 32]),
   (1, [35, 19, 31]), (0, [3, 33]), (0, [25, 36]), (0, [37, 36]), (0, [14, 38]), (1, [13, 34, 39]), (4, [40, 41])]
def stepsTurn (a : At) : Seg :=
  { line a.turn (.code a.tail) with
    wins := [⟨0, 0, 78, true⟩, ⟨1, 0, 6, false⟩, ⟨2, 0, 6, false⟩], given := [(x 3, .ptr 2 288), (x 1, .ptr 3 48), (x 2, .ptr 4 48)], more := [x 0]
    left := [(x 3, .ptr 2 288), (fv 0, .inp 0), (fv 1, .ptr 3 0), (fv 2, .ptr 4 0)]
    ends := [0, 6, 12, 18].flatMap (cells 0), program := stepping.fn 1 15 [42, 43, 34, 38] }
def stepsAgain (a : At) : Seg :=
  { line a.tail (.code a.turn) with nums := [fv 0, fv 1, fv 2], outs := [x 0, x 1, x 2], path := [true], kept := A64.xLoc 3 :: framed, control := ⟨3, less 0 3, [.n 3, .n 1, .n 2, .n 5]⟩ }
def stepsSegs (a : At) : List Seg :=
  [enter a 4 [x 3, x 1, x 2, x 0] ⟨4, [op .add (.n 0) (.c 288), op .mul (.n 3) (.c 48), op .add (.n 1) (.n 5), op .add (.n 2) (.n 5)], [.n 4, .n 6, .n 7, .n 3]⟩,
   stepsAgain a, leave a (fv 0) [fv 1, fv 2], stepsTurn a]

def units : List (String × Nat × (At → List Seg)) :=
  [("Lgo_mulwords", 0, Way.round.segs 0), ("Lgo_sqrwords", 0, Way.one.segs 2), ("Lgo_addwords", 3, Way.two.segs 3), ("Lgo_subwords", 3, Way.two.segs 4),
   ("Lgo_doublewords", 0, doubleSegs), ("Lgo_stepswords", 3, stepsSegs)]
def counted (p : Program) (S : Seg) : Nat := stepsTo p (S.job p.data.length 0) S.exit
def passes (p : Program) (t : Trie Fn) (S : Seg) (k : Nat) : Bool := { S with steps := k }.ok p t

/-- The functions of the subroutines. -/
def subroutines (p : Program) : List Fn :=
  let acc (i : Nat) := (List.range' i 6).map x
  let one (name : String) (ins : List Place) (memory : Bool) : Fn :=
    let S : Seg := { line (entryOf p name) (.inp ins.length) with
      more := ins ++ [x 30], ends := if memory then cells 0 0 else acc 4
      wins := if memory then [⟨0, 0, 6, true⟩, ⟨1, 0, 6, false⟩, ⟨2, 0, 6, false⟩] else [], given := if memory then [(x 0, .ptr 2 0), (x 1, .ptr 3 0), (x 2, .ptr 4 0)] else [] }
    let j := S.job p.data.length
    let f := ((check p (j (stepsTo p (j 0) S.exit))).getD default).2
    let order := (if !memory then [] else if name = "Lgo_sqr_local" then cells 1 0 else cells 1 0 ++ cells 2 0) ++ ins
    let args := S.ins.map fun a => if order.contains a then [(⟨.n (order.idxOf a), 0, 64⟩ : Slice)] else []
    ((normAt false .nil 0 f order.length args).bind (flatten .nil 0)).getD default
  [one "Lgo_mul_local" [] true, one "Lgo_muladd_local" (acc 4) true, one "Lgo_sqr_local" [] true, one "Lgo_add_local" (acc 4 ++ acc 10) false, one "Lgo_sub_local" (acc 4 ++ acc 10) false]

end NistP.GoSmall.Asm.Arm
