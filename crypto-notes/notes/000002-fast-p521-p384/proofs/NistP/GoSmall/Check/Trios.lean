import NistP.GoSmall.Check.Segments
import NistP.GoSmall.Check.Find
/-! # The pieces of the units of trios_arm64.s (not trusted) -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def x (n : Nat) : Place := .reg (A64.xLoc n)
def sp : Place := .reg A64.spLoc
/-- What Go's convention keeps, but sp, x29 and x30. -/
def steady : List Loc := [A64.xLoc 18, A64.xLoc 28, A64.fpcrLoc, A64.ditLoc]
def framed : List Loc := A64.spLoc :: A64.xLoc 29 :: steady
def word1 (i : Nat) : Place := .cell 1 i

/-- A curve and a kind of core.  Functions of lanes are numbered from `fns` on. -/
structure Kind where
  (name : String) (limbs sve fns : Nat)

/-- The places in the code: behind the calls of a unit, and its labels. -/
def calls (p : Program) (unit : String) : List Nat :=
  let e := entryOf p unit
  let body := (p.code.zipIdx.drop e).takeWhile fun i => i.2 = e || !p.labels.any fun l => l.2 = i.2 && !l.1.startsWith (unit ++ "_")
  body.filterMap fun i => if i.1.mn matches .a .bl then some (i.2 + 1) else none
def label (p : Program) (unit : String) (i : Nat) : Nat := entryOf p s!"{unit}_{i}"

namespace Kind
variable (K : Kind)
def seg (entry : Nat) (exit : Val) : Seg := { entry, exit, limbs := K.limbs, stride := 680, below := 3, stack := 1, kept := framed, given := [(x 3, .ptr 1 0)], left := [(x 3, .ptr 1 0)] }
/-- The flats of a piece that calls a subroutine. -/
def addends (w : Bool) : List (Nat × Nat × Bool) := (List.range K.limbs).map fun k => (4 * k, 4 * k + 3, w)
def aside (first : Nat) : List (Nat × Nat × Bool) := [(36, 180, true), (180, 185, false), (first, 185, true), (186, 187, false)]
def sveIs : Place × Val := (word1 186, .c (.ofNat 64 K.sve))

def o (k : Op) (a b : Atom) : Stmt := .op k a b (.c 0)
/-- n − 1, which is not zero; or is zero. -/
def more : Fn := ⟨1, [o .sub (.n 0) (.c 1), o .eqz (.n 1) (.c 0), o .ltu (.n 2) (.c 1)], [.n 1, .n 3]⟩
def done : Fn := ⟨2, [o .sub (.n 0) (.c 1), o .eqz (.n 2) (.c 0), o .ltu (.n 3) (.c 1), o .eqz (.n 4) (.c 0)], [.n 5]⟩
def doubleHead : Fn := ⟨3, [o .shl (.n 1) (.c 3), o .add (.n 0) (.n 3), o .add (.n 4) (.c 1536)], [.n 0, .n 5, .n 2]⟩
def stepsHead : Fn := ⟨5, [o .add (.n 2) (.n 4), o .add (.n 3) (.n 4), o .add (.n 0) (.c 1536), o .shl (.n 1) (.c 3), o .add (.n 7) (.n 8), o .shl (.n 5) (.c 3), o .add (.n 7) (.n 10),
  o .shl (.n 6) (.c 3), o .add (.n 7) (.n 12)], [.n 0, .n 9, .n 11, .n 13, .n 4]⟩

/-- The frame is made, and the registers `outs` follow from the arguments. -/
def head (entry exit args : Nat) (outs : List Nat) (control : Fn) : Seg :=
  { K.seg entry (.code exit) with
    control
    saves := true, stack := args + 3, given := [(sp, .ptr 0 32)], nums := (List.range (args + 1)).map fun i => .cell 0 (5 + i), more := [x 29, x 30], outs := outs.map x
    left := [(sp, .ptr 0 16), (.cell 0 1, .inp (args + 1)), (.cell 0 2, .inp (args + 2))], kept := steady }
/-- The return, with the count in `count`. -/
def back (entry : Nat) (count : List Place) (path : List Bool) (control : Fn) : Seg :=
  { K.seg entry (.inp count.length) with
    control
    given := [(x 3, .ptr 1 0), (sp, .ptr 0 16)], flats := [(180, 184, false)], nums := count ++ [.cell 0 2], more := [.cell 0 1], path
    left := [(sp, .ptr 0 32), (x 29, .inp (count.length + 1)), (x 30, .inp count.length)], kept := steady }

/-- The elements from which each product of a round follows: places from base 0, or v (24) and y (25). -/
def doubling : List (Nat × List (List Nat)) := [(8, [[7, 4, 6], [6], [7, 4], [7, 4, 6]]), (4, [[8, 11], [8, 10, 5], [8, 10], [8, 10, 9]])]
def stepping : List (Nat × List (List Nat)) :=
  [(0, [[13, 12, 17], [13, 12, 15], [25, 10, 15]]), (3, [[1, 17], [24, 16], [2, 0]]), (6, [[2, 5, 3], [10, 5], [5]]),
   (9, [[6, 1], [7, 8], [6, 3, 15]]), (12, [[13, 8, 9], [4, 8], [11, 8, 6]]), (15, [[25, 10, 14], [16, 8], [13, 12]])]
def named (i : Nat) : El := if i = 24 then .plane 1 0 else if i = 25 then .plane 2 0 else .plane 0 i
def products (first : Nat) (r : Nat × List (List Nat)) : List Piece := r.2.zipIdx.map fun l => ⟨first + l.2, l.1.map named, .plane 0 (r.1 + l.2)⟩
/-- The window of n elements, of which these are written. -/
def cut (n : Nat) (l : List (Nat × Nat)) : List Win := ⟨0, 0, n, false⟩ :: l.map fun r => ⟨0, r.1, r.2, true⟩

def doubleRound (turn : Nat) (backs : List Nat) (i : Nat) : Seg :=
  let r := doubling.getD i default
  { K.seg (if i = 0 then turn else backs.getD 0 0) (.code (backs.getD i 0)) with
    wins := cut 16 [(0, 4), (12, 16), (r.1, r.1 + 4)], flats := aside (if i = 0 then 183 else 184), pieces := products (K.fns + 4 * i) r
    given := [(x 3, .ptr 1 0), (word1 180, .ptr 2 0), K.sveIs], more := [if i = 0 then x 7 else word1 183, word1 181, word1 182], left := (x 3, .ptr 1 0) :: if i = 0 then [(word1 183, .inp 0)] else [] }
def park (turn : Nat) : Seg :=
  { K.seg (turn - 1) (.code turn) with flats := [(180, 181, true)], given := [(x 3, .ptr 1 0), (x 4, .ptr 2 0)], left := [(x 3, .ptr 1 0), (word1 180, .ptr 2 0)], kept := A64.xLoc 7 :: framed }
def doubleAgain (turn : Nat) (backs : List Nat) : Seg :=
  { K.seg (backs.getD 1 0) (.code turn) with flats := [(180, 184, false)], nums := [word1 183], outs := [x 7], path := [true], control := more }
def doubleAt (entry turn : Nat) (backs : List Nat) : List Seg :=
  [K.head entry (turn - 1) 2 [3, 4, 7] doubleHead, K.park turn, K.doubleRound turn backs 0, K.doubleRound turn backs 1, K.doubleAgain turn backs, K.back (backs.getD 1 0) [word1 183] [false] done]
def doubleSegs (p : Program) : List Seg := let u := "Lgo_double" ++ K.name; K.doubleAt (entryOf p u) (label p u 0) (calls p u)

def parked : List (Place × Val) := [(word1 180, .ptr 2 0), (word1 181, .ptr 3 8), (word1 182, .ptr 4 0)]
def stepsRound (turn : Nat) (backs : List Nat) (i : Nat) : Seg :=
  let r := stepping.getD i default
  { K.seg (if i = 0 then turn else backs.getD (i - 1) 0) (.code (backs.getD i 0)) with
    wins := cut 24 [(18, 24), (r.1, r.1 + 3)] ++ [⟨1, 0, 1, false⟩, ⟨2, 0, 1, false⟩], flats := aside (if i = 0 then 180 else 184) ++ K.addends true, pieces := products (K.fns + 8 + 3 * i) r
    given := (x 3, .ptr 1 0) :: K.sveIs :: if i = 0 then [(x 4, .ptr 2 0), (x 5, .ptr 3 16), (x 6, .ptr 4 8)] else parked
    more := [if i = 0 then x 7 else word1 183]
    left := (x 3, .ptr 1 0) :: if i = 0 then (word1 183, .inp 0) :: parked else if i = 5 then (List.range K.limbs).flatMap fun k => [(word1 (4 * k + 1), .c 0), (word1 (4 * k + 2), .c 0)] else [] }
def stepsAgain (turn : Nat) (backs : List Nat) : Seg :=
  { K.seg (backs.getD 5 0) (.code turn) with
    flats := [(180, 184, false)], nums := [word1 183], outs := [x 7], path := [true], control := more, given := (x 3, .ptr 1 0) :: parked, left := [(x 3, .ptr 1 0), (x 4, .ptr 2 0), (x 5, .ptr 3 8), (x 6, .ptr 4 0)] }
def stepsBack (backs : List Nat) : Seg :=
  let b := K.back (backs.getD 5 0) [word1 183] [false] done
  { b with flats := b.flats ++ (List.range K.limbs).map (fun k => (4 * k, 4 * k + 1, true)), more := b.more ++ [word1 180, word1 181, word1 182]
           left := b.left ++ (List.range K.limbs).map fun k => (word1 (4 * k), .c 0) }
def stepsAt (entry turn : Nat) (backs : List Nat) : List Seg :=
  K.head entry turn 4 [3, 4, 5, 6, 7] stepsHead :: (List.range 6).map (K.stepsRound turn backs) ++ [K.stepsAgain turn backs, K.stepsBack backs]
def stepsSegs (p : Program) : List Seg := let u := "Lgo_steps" ++ K.name; K.stepsAt (entryOf p u) (label p u 0) (calls p u)
end Kind

/-- The steps and the control, as a search finds them. -/
def Seg.found (S : Seg) (p : Program) : Seg :=
  let nD := p.data.length
  let S := { S with steps := stepsTo p (S.job nD 0) S.exit }
  let f := ((check p (S.job nD S.steps)).getD default).2
  let args := (List.range f.nIn).map fun i => if i < S.nums.length then [(⟨.n i, 0, 64⟩ : Slice)] else []
  { S with control := ((normAt false .nil 0 (Seg.opened f (f.outs.take S.outs.length ++ Seg.asserts f)) S.nums.length args).bind (flatten .nil 0)).getD default }

/-- With some number of steps. -/
def Seg.Passes (S : Seg) (p : Program) (table : Trie Fn) : Prop := ∃ k, { S with steps := k }.ok p table = true
def Seg.counted (S : Seg) (p : Program) : Seg := { S with steps := stepsTo p (S.job p.data.length 0) S.exit }

/-- The functions of its pieces. -/
def Seg.lanes (S : Seg) (p : Program) : List (Nat × Fn) :=
  let f := ((check p (S.job p.data.length S.steps)).getD default).2
  S.pieces.zipIdx.map fun (x, j) =>
    let at' := x.ins.flatMap fun e => (List.range S.limbs).map (S.first e + ·)
    let args := (List.range f.nIn).map fun i => if at'.contains i then [(⟨.n (at'.idxOf i), 0, 64⟩ : Slice)] else []
    (x.fn, ((normAt false .nil 0 (Seg.opened f ((f.outs.drop (S.outs.length + S.limbs * j)).take S.limbs)) at'.length args).bind (flatten .nil 0)).getD default)

def kinds : List Kind := [⟨"384", 8, 0, 0⟩, ⟨"384", 8, 1, 40⟩, ⟨"521", 9, 0, 80⟩, ⟨"521", 9, 1, 120⟩]

end NistP.GoSmall.Asm.Arm
