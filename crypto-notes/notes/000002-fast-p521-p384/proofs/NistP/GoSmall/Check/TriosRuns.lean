import NistP.GoSmall.Check.Trios
/-! # The pieces of products, sum and move of trios_arm64.s (not trusted) -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- A turn writes r elements of d and `spare` spare ones, and reads len elements of each source, from lo − 2 on.  Bases lie two elements before
d (0), a (1) and b (2); base 3 is at the spare ones.  A source near d is at `some e` from base 0. -/
structure Pass where
  (r lo len spare : Nat)
  sides : List (Option Nat)
  deriving DecidableEq, Repr, Inhabited

def sideWin (lo len : Nat) : Option Nat × Nat → Win
  | (none, b) => ⟨b, lo, lo + len, false⟩
  | (some e, _) => ⟨0, e + lo - 2, e + lo - 2 + len, false⟩
def sideEl (j : Nat) : Option Nat × Nat → El
  | (none, b) => .plane b (2 + j)
  | (some e, _) => .plane 0 (e + j)
/-- The pointer, `back` bytes before the source. -/
def sidePtr (back : W) : Option Nat × Nat → Val
  | (none, b) => .ptr (2 + b) (16 - back)
  | (some e, _) => .ptr 2 (.ofNat 64 (8 * e) - back)
def Pass.wins (P : Pass) : List Win :=
  ⟨0, 2, 2 + P.r, true⟩ :: (P.sides.zipIdx 1).map (sideWin P.lo P.len) ++ if P.spare = 0 then [] else [⟨3, 0, P.spare, true⟩]
def Pass.ptrs (P : Pass) (back : W) : List (Place × Val) := (P.sides.zipIdx 1).map fun s => (x s.2, sidePtr back s)
def Pass.ins (P : Pass) (j : Nat) : List El := (P.sides.zipIdx 1).map (sideEl j)
def pairsOf (l : List (Option Nat)) : List (List (Option Nat)) := l.flatMap fun a => l.map fun b => [a, b]

def copy (n : Nat) : Fn := ⟨n, [], (List.range n).map .n⟩

/-- If input 0 is r − shift, for lo ≤ r ≤ hi, the path is taken, and result 0, if there is one, is r − less.  The results `picked` are those of g. -/
structure Rule where
  (lo hi : Nat)
  less : Nat := 0
  shift : Nat := 0
  picked : List Nat := []
  g : Fn := ⟨1, [], []⟩
  deriving Inhabited
def Rule.ok (R : Rule) (outs : Nat) (c : Fn) : Bool :=
  wfBody c.nIn c.body && 0 < c.nIn && sameFn .nil 0 (c.pick R.picked) R.g && (List.range' R.lo (R.hi + 1 - R.lo)).all fun r =>
    holdsAt c 0 (.ofNat 64 r - .ofNat 64 R.shift) outs (.replicate (c.outs.length - outs) 1) && (outs == 0 || holdsAt c 0 (.ofNat 64 r - .ofNat 64 R.shift) 0 [.ofNat 64 r - .ofNat 64 R.less])
def Seg.ruled (S : Seg) (R : Rule) (p : Program) (table : Trie Fn) (c : Fn) (k : Nat) : Bool := R.ok S.outs.length c && { S with control := c, steps := k }.ok p table
def Seg.Ruled (S : Seg) (R : Rule) (p : Program) (table : Trie Fn) : Prop := ∃ c, R.ok S.outs.length c = true ∧ { S with control := c }.Passes p table

namespace Kind
variable (K : Kind) (p : List Nat)      -- places in the code: the entry, labels, and behind the calls
/-- Elements a turn. -/
def wide : Nat := 12 - K.limbs
def spots (p : Program) (u : String) : List Nat := let u := "Lgo_" ++ u ++ K.name; entryOf p u :: (List.range 3).map (label p u) ++ [(calls p u).headD 0, (calls p u).getLastD 0]
def lab (i : Nat) : Nat := p.getD (i + 1) 0
def w3 : Place × Val := (x 3, .ptr 1 0)

/-! products: lanes 0 to 2 of three, 3 to 6 of four; 7 copies -/
def backOf (r : Nat) : Nat := lab p (if r = 4 then 3 else 4)
/-- w + 1536 + 8i for the inputs from 1 to n; then the other inputs. -/
def pointers (nIn n : Nat) (w : Bool) : Fn :=
  ⟨nIn, o .add (.n 0) (.c 1536) :: (List.range n).flatMap fun i => [o .shl (.n (1 + i)) (.c 3), o .add (.n nIn) (.n (nIn + 1 + 2 * i))],
    (if w then [.n 0] else []) ++ (List.range n).map (fun i => .n (nIn + 2 + 2 * i)) ++ (List.range' (n + 1) (nIn - n - 1)).map .n⟩
def mulHead : Seg := K.head (p.headD 0) (lab p 0 - 6) 5 [3, 0, 1, 2, 5, 6] (pointers 6 3 true)
def branch (one : Bool) : Seg :=
  { K.seg (lab p 0 - 6) (.code (if one then lab p 0 - 4 else lab p 1)) with nums := [x 6], outs := [x 6], path := [!one], kept := [0, 1, 2, 5].map A64.xLoc ++ framed }
def low : List Loc := [0, 1, 5].map A64.xLoc ++ framed
def spreadStart : Seg :=
  { K.seg (lab p 0 - 4) (.code (lab p 0)) with
    given := [w3, (x 2, .ptr 2 0)], left := [w3, (x 2, .ptr 2 0), (x 4, .ptr 1 6912), (x 8, .ptr 2 (.ofNat 64 (5440 * K.limbs)))], kept := low }
def spread : Seg :=
  { K.seg (lab p 0) (.code (lab p 1)) with
    given := [w3, (x 2, .ptr 2 0), (x 4, .ptr 3 0), (x 8, .ptr 2 (.ofNat 64 (5440 * K.limbs)))], left := [w3, (x 2, .ptr 1 6912), (x 6, .c (.ofNat 64 K.wide))], kept := low
    wins := [⟨0, 0, 1, false⟩, ⟨1, 0, 4, true⟩], pieces := (List.range 4).map fun j => ⟨7, [.plane 0 0], .plane 1 j⟩ }
def periodic : Seg :=
  { K.seg (lab p 1) (.code (lab p 2)) with
    nums := [x 2, x 6], outs := [x 2, word1 180, word1 181], flats := [(180, 182, true)], kept := low
    control := ⟨2, [o .shl (.n 1) (.c 3), o .add (.n 0) (.n 2)], [.n 0, .n 0, .n 3]⟩ }
/-- Up to the call, with r elements in this turn. -/
def choose (r : Nat) : Seg :=
  { K.seg (lab p 2) (.code (backOf p r - 3)) with
    given := [w3, (x 0, .ptr 2 16), (x 1, .ptr 3 16), (x 2, .ptr 4 16)], nums := [x 5], outs := [x 5]
    path := (if K.wide = 4 then [decide (r < 4)] else []) ++ if r = 4 then [] else if r = 3 then [true] else [false, r == 2]
    left := w3 :: if r = 1 then [(x 0, .ptr 1 6944), (x 4, .ptr 2 16), (x 1, .ptr 3 0), (x 2, .ptr 4 0)]
      else [(x 0, .ptr 2 16), (x 4, if r = 2 then .ptr 1 6944 else .ptr 2 32), (x 1, .ptr 3 16), (x 2, .ptr 4 16)] }
def mulPass (r : Nat) (s : List (Option Nat)) : Pass := ⟨r, if r = 1 then 0 else 2, max r 3, 3 - r, s⟩
def lane (r j : Nat) : Nat := if r = 4 then 3 + j else if r = 1 then 2 else j
def multiply (r : Nat) (s : List (Option Nat)) : Seg :=
  let P := mulPass r s
  let at' : List (Place × Val) := (x 0, if r = 1 then .ptr 5 0 else .ptr 2 16) :: P.ptrs (if r = 1 then 16 else 0)
  { K.seg (backOf p r - 3) (.code (backOf p r)) with
    wins := P.wins, flats := [(36, 180, true), (182, 183, true), (184, 185, true), (186, 187, false)] ++ if r = 4 then [] else K.addends false
    given := w3 :: K.sveIs :: (x 4, if r = 1 then .ptr 2 16 else if r = 2 then .ptr 5 0 else .ptr 2 32) :: at', more := x 5 :: (List.range K.limbs).flatMap fun k => (if r = 1 then [0, 1] else if r = 2 then [2] else []).map fun j => word1 (4 * k + j)
    left := w3 :: (word1 182, .inp 0) :: at'
    pieces := (List.range r).map fun j => ⟨lane r j, P.ins j ++ (if r = 4 then [] else [.flat (lane r j) 4]), .plane 0 (2 + j)⟩ }
def again : Seg :=
  { K.seg (backOf p K.wide) (.code (lab p 2)) with
    given := [w3, (x 0, .ptr 2 16), (x 1, .ptr 3 16)], left := [w3, (x 0, .ptr 2 (.ofNat 64 (16 + 8 * K.wide))), (x 1, .ptr 3 (.ofNat 64 (16 + 8 * K.wide)))]
    flats := [(180, 183, false)], nums := [word1 182, x 2, word1 180, word1 181], outs := [x 5, x 2], path := [true] }
def mulBack (r : Nat) : Seg := let b := K.back (backOf p r) [word1 182] [false] default; { b with more := b.more ++ [x 0, x 1, x 2, word1 180, word1 181] }
def near (r : Nat) : List (Option Nat) := if r = 1 then [none, some 2, some 3, some 4] else if r = 2 then [none, some 2, some 0] else [none, some 2]
def mulCases : List (Nat × List (Option Nat)) := (List.range' 1 K.wide).flatMap fun r => (pairsOf (near r)).map (r, ·)
/-- What x5 loses before the call. -/
def early (r : Nat) : Nat := if r = 4 then 0 else 2
def mulPlain : List Seg := [K.mulHead p, K.spreadStart p, K.spread p, K.periodic p]
def mulRuled : List (Seg × Rule) :=
  [(K.branch p true, { lo := 1, hi := 1 }), (K.branch p false, { lo := 2, hi := 680 }),
   (K.again p, { lo := K.wide - early K.wide + 1, hi := 680, less := K.wide - early K.wide, picked := [1]
                 g := ⟨4, [o .add (.n 1) (.c (.ofNat 64 (8 * K.wide))), o .sub (.n 4) (.n 3), .op .mux (.n 5) (.n 4) (.n 2)], [.n 6]⟩ })] ++
  (List.range' 1 K.wide).flatMap fun r => [(K.choose p r, { lo := r, hi := if r = K.wide then 680 else r, less := early r }),
    (K.mulBack p r, { lo := r, hi := r, shift := early r, g := ⟨2, [], []⟩ })]

/-! sum and move, which have no frame: lanes 8, 9 add, 10, 11 subtract -/
def all : List Loc := A64.xLoc 30 :: framed
def leaf (entry : Nat) (exit : Val) : Seg := { entry, exit, limbs := K.limbs, stride := 680, stack := 1, kept := all }
/-- The last argument is the constant k, which goes to x6. -/
def leafHead (exit args : Nat) (k : W) (outs : List Nat) : Seg :=
  { K.leaf (p.headD 0) (.code exit) with
    stack := args + 2, given := [(sp, .ptr 0 0), (.cell 0 (args + 1), .c k)], nums := (List.range args).map fun i => .cell 0 (1 + i), outs := outs.map x, control := pointers args (args - 2) false
    left := [(sp, .ptr 0 0), (x 6, .c k)], kept := A64.xLoc 30 :: A64.xLoc 29 :: steady }
/-- Two elements and more to come (0), the last two (1), or the last one (2). -/
def twoAt (turn how : Nat) (k : W) (s : List (Option Nat)) (pieces : Pass → List Piece) : Seg :=
  let P : Pass := ⟨if how = 2 then 1 else 2, 2, 2, 0, s⟩
  { K.leaf turn (if how = 0 then .code turn else .inp 1) with
    wins := P.wins, given := (x 0, .ptr 2 16) :: (x 6, .c k) :: P.ptrs 0, nums := [x 5, x 30], outs := [x 5], path := if how = 2 then [true] else [false, how == 0]
    left := (x 30, .inp 1) :: if how = 0 then (x 0, .ptr 2 32) :: (x 6, .c k) :: P.ptrs (-16) else [], kept := framed, pieces := pieces P }
def twoRule (how : Nat) : Rule := { lo := if how = 0 then 3 else if how = 1 then 2 else 1, hi := if how = 0 then 680 else if how = 1 then 2 else 1, less := if how = 2 then 0 else 2, g := ⟨2, [], []⟩ }
def sign (minus : Bool) : W := if minus then -1 else 0
def sumHead (minus : Bool) : Seg := K.leafHead p (lab p 0) 5 (sign minus) [0, 1, 2, 5]
def sumTurn (minus : Bool) (how : Nat) (s : List (Option Nat)) : Seg :=
  K.twoAt (lab p 0) how (sign minus) s fun P => (List.range P.r).map fun j => ⟨8 + 2 * minus.toNat + j, P.ins j, .plane 0 (2 + j)⟩
def close (how : Nat) : List (Option Nat) := if how = 2 then [none, some 2, some 1] else [none, some 2]
def sumRuled (minus : Bool) : List (Seg × Rule) := [0, 1, 2].flatMap fun how => (pairsOf (close how)).map fun s => (K.sumTurn p minus how s, twoRule how)
def moveHead (step : Bool) : Seg := K.leafHead p (if step then lab p 0 else p.headD 0 + 7) 4 (if step then 1 else 0) [0, 1, 5]
def moveLoad : Seg :=
  { K.leaf (p.headD 0 + 7) (.code (lab p 0)) with
    wins := [⟨0, 0, 1, false⟩], given := [(x 1, .ptr 2 0)], kept := [0, 5, 6].map A64.xLoc ++ all, pieces := [0, 1].map fun j => ⟨7, [.plane 0 0], .lane 0 j⟩ }
def moveTurn (how : Nat) (s : Option Nat) : Seg := K.twoAt (lab p 0) how 1 [s] fun P => (List.range P.r).map fun j => ⟨7, P.ins j, .plane 0 (2 + j)⟩
def fillTurn (how : Nat) : Seg :=
  K.twoAt (lab p 0) how 0 [] fun P => (List.range P.r).map (fun j => ⟨7, [.lane 0 j], .plane 0 (2 + j)⟩) ++ [0, 1].map fun j => ⟨7, [.lane 0 j], .lane 0 j⟩
def movePlain : List Seg := [K.moveHead p true, K.moveHead p false, K.moveLoad p]
def moveRuled : List (Seg × Rule) := (K.moveTurn p 2 (some 1), twoRule 2) :: [0, 1, 2].flatMap fun how => [(K.moveTurn p how none, twoRule how), (K.fillTurn p how, twoRule how)]

/-- The functions of the lanes, from the turns without overlaps. -/
def runLanes (p : Program) : List (Nat × Fn) :=
  ((List.range' 3 (K.wide - 2)).map (K.multiply (K.spots p "products") · [none, none]) ++ [false, true].map (K.sumTurn (K.spots p "sum") · 0 [none, none])).flatMap fun S => (S.found p).lanes p
end Kind

end NistP.GoSmall.Asm.Arm
