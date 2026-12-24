import NistP.GoSmall.Check.Blocks
/-!
# The lookup of the field `planes`: what is checked of its code

It runs from entry to block, and for each four digits from there to group, through the groups of eight entries to out, where it stores the x, and to
signs, where it stores the y.  Counts are constants in each run.  Nothing here is trusted: GoSmall/Asm/Seek.lean proves what the checks give.
-/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- On (y, r, t0 … t7): t[r mod 8] if y < 8, else r. -/
def pickFn : Fn := ⟨10, [.op .ltu (.n 0) (.c 8) (.c 0), .cat [⟨.n 1, 0, 3⟩], .sel (.n 11) ((List.range 8).map fun i => .n (2 + i)), .op .mux (.n 10) (.n 12) (.n 1)], [.n 13]⟩
def lessFn : Fn := ⟨1, [.op .sub (.n 0) (.c 8) (.c 0)], [.n 1]⟩
/-- On (mask, r, b): b − r if bit j of the mask is set, else r. -/
def signFn (j : Nat) : Fn := ⟨3, [.cat [⟨.n 0, j, 1⟩], .op .sub (.n 2) (.n 1) (.c 0), .op .mux (.n 3) (.n 4) (.n 1)], [.n 5]⟩
def indexFn (j : Nat) : Fn := ⟨1, [.cat [⟨.n 0, 16 * j + 1, 14⟩]], [.n 1]⟩
def oddFn (m : Nat) : Fn := ⟨1, (List.range m).flatMap (fun j => [.cat [⟨.c 0, 0, 63⟩, ⟨.n 0, 16 * j, 1⟩], .op .eqz (.n (1 + 3 * j)) (.c 0) (.c 0), .op .xor (.n (2 + 3 * j)) (.c 1) (.c 0)]) ++
  [.cat ((List.range m).map fun j => ⟨.n (3 + 3 * j), 0, 1⟩)], [.n (1 + 3 * m)]⟩
def scanFns : List Fn := [pickFn, lessFn] ++ (List.range 4).map signFn ++ (List.range 4).map indexFn ++ (List.range 5).map oddFn
def scanTable : Trie Fn := scanFns.zipIdx.foldl (fun t e => t.set e.2 e.1) .nil
/-- Result o of f is function i of the arguments. -/
def callsOne (f : Fn) (o i : Nat) (args : List Atom) : Bool := args.all (·.lt f.nIn) && sameFn scanTable 2 (f.pick [o]) ⟨f.nIn, [.app i args 1], [.n f.nIn]⟩

/-- The register is left alone, or ends as it began. -/
def kept (c : Contract) (l : Loc) : Bool := free c l || c.pre.any fun e => e.1 == .reg l && (closed e.2 || e.2 matches .inp _) && c.post.contains e

/-- w + 8d, w + 8a -/
def twoPointers : Fn := ⟨3, [.op .shl (.n 1) (.c 3) (.c 0), .op .shl (.n 2) (.c 3) (.c 0), .op .add (.n 0) (.n 3) (.c 0), .op .add (.n 0) (.n 4) (.c 0)], [.n 5, .n 6]⟩

structure Scanner where
  (entry block group out signs limbs : Nat)
  bias : List W
  pickAll : Fn := default
  heads : List Fn := []      -- for one to four digits
  tails : List Fn := []
  steps : List Nat := []     -- of the parts; the last for the end

namespace Scanner
variable (U : Scanner) (nD : Nat)

def job (entry : Nat) (regions : List Region) (pre : List (Place × Val)) (nArg : Nat) (pub : List Nat) (outs : List Place) (steps : Nat) : Job :=
  { entry, regions, aligns := [], pre, nArg, pub, outs, steps, uses := [] }
def lanes (r n : Nat) : List Place := (List.range (4 * n)).map fun i => .reg (Loc.v (r + i / 4) (i % 4))
def ins (l : List Place) (first : Nat) : List (Place × Val) := l.zipIdx.map fun e => (e.1, .inp (first + e.2))
def eights : List (Loc × Val) := (List.range 4).map fun j => (Loc.v 3 j, .c 8)
def mask (x : Nat) : W := .ofNat 64 (2 ^ min x 16 - 1)
def window (b : Nat) : List Region := (List.range U.limbs).map fun k => ⟨b, 8 * (1032 * k), 8 * (1032 * k) + 32, true⟩
def cells (b : Nat) : List Place := (List.range (4 * U.limbs)).map fun i => .cell b (1032 * (i / 4) + i % 4)
/-- What all parts but the first and the last leave alone. -/
def steady : List Loc := [4, 5, 6, 7, 9, 10, Loc.mxcsr]

def first : Nat → Job := job U.entry [⟨nD, 0, 80, false⟩] ((.reg 4, .ptr nD 0) :: ins ([1, 2, 3, 4, 5, 7, 8].map (.cell nD)) 0) 3 [0, 1, 2] [.reg 7, .reg 6]
def head (x : Nat) : Nat → Job := job U.block [⟨nD + 3, 0, 16, false⟩]
  [(.reg 1, .c (.ofNat 64 x)), (.reg 2, .ptr (nD + 3) 0), (.cell (nD + 3) 0, .inp 0), (.cell (nD + 3) 1, .inp 1), (.reg 9, .inp 2), (.reg 10, .inp 3)] 2 []
  (.reg (Loc.k 1) :: lanes 0 1 ++ lanes 8 (2 * U.limbs))
def body (g : Nat) : Nat → Job := job U.group [⟨nD + 4, 0, 128 * U.limbs, false⟩]
  (regs ((0, .ptr (nD + 4) 0) :: (3, .c (.ofNat 64 (16 * U.limbs * g))) :: eights) ++
    ins (lanes 0 1 ++ lanes 8 (2 * U.limbs) ++ (List.range (16 * U.limbs)).map (.cell (nD + 4))) 0) (4 + 24 * U.limbs) [] (lanes 0 1 ++ lanes 8 (2 * U.limbs))
def put (m : Nat) : Nat → Job := job U.out (U.window (nD + 1))
  ([(.reg 7, .ptr (nD + 1) 0), (.reg (Loc.k 7), .c (mask m))] ++ ins (lanes 8 U.limbs ++ U.cells (nD + 1)) 0) 0 [] []
def tail (x : Nat) : Nat → Job := job U.signs (⟨nD, 0, 8, false⟩ :: U.window (nD + 2))
  (regs [(4, .ptr nD 0), (7, .ptr (nD + 1) 0), (6, .ptr (nD + 2) 0), (2, .ptr (nD + 3) 0), (1, .c (.ofNat 64 x)), (Loc.k 7, .c (mask x))] ++
    ins (.reg (Loc.k 1) :: lanes (8 + U.limbs) U.limbs ++ U.cells (nD + 2) ++ [.cell nD 0]) 0) (1 + 8 * U.limbs) [] (U.cells (nD + 2))

variable (p : Program)
def step (i : Nat) : Nat := U.steps.getD i 0

def firstOk : Bool :=
  runs p (U.first p.data.length) (U.step 0) (.code U.block) fun c f => noAsserts f && sameFn .nil 0 f twoPointers &&
    [(Place.reg 7, Val.out 0), (.reg 6, .out 1), (.reg 2, .inp 3), (.reg 1, .inp 4), (.reg 9, .inp 5), (.reg 10, .inp 6)].all c.post.contains &&
    gives c [] ((4, .ptr p.data.length 0) :: eights) && free c 5 && free c Loc.mxcsr

def headOk (x : Nat) : Bool :=
  runs p (U.head p.data.length x) (U.step 1) (.code U.group) fun c f => f == U.heads.getD (min x 4 - 1) default &&
    (.reg (Loc.k 1) :: lanes 0 1 ++ lanes 8 (2 * U.limbs)).zipIdx.all (fun e => c.post.contains (e.1, .out e.2)) &&
    [(Place.reg 0, Val.inp 2), (.reg 3, .inp 3), (.reg (Loc.k 7), .c (mask x))].all c.post.contains && (1 :: 2 :: steady ++ eights.map (·.1)).all (kept c)
def headFnOk (m : Nat) : Bool :=
  let f := U.heads.getD (m - 1) default
  noAsserts f && f.nIn == 2 && callsOne f 0 (10 + m) [.n 0] && (List.range m).all (fun j => callsOne f (1 + j) (6 + j) [.n 0]) &&
    (List.range (8 * U.limbs)).all fun i => f.outs[5 + i]? == f.outs[1 + i % 4]?

def bodyOk (g : Nat) : Bool :=
  runs p (U.body p.data.length g) (U.step 2) (.code (if 1 < g then U.group else U.out)) fun c f => f == U.pickAll &&
    (lanes 0 1 ++ lanes 8 (2 * U.limbs)).zipIdx.all (fun e => c.post.contains (e.1, .out e.2)) &&
    [(Place.reg 0, Val.ptr (p.data.length + 4) (.ofNat 64 (128 * U.limbs))), (.reg 3, .c (.ofNat 64 (16 * U.limbs * (g - 1))))].all c.post.contains &&
    (1 :: 2 :: Loc.k 1 :: Loc.k 7 :: steady ++ eights.map (·.1)).all (kept c)
def bodyFnOk : Bool :=
  noAsserts U.pickAll && U.pickAll.nIn == 4 + 24 * U.limbs && (List.range 4).all (fun j => callsOne U.pickAll j 1 [.n j]) &&
    (List.range (8 * U.limbs)).all fun i => callsOne U.pickAll (4 + i) 0 (.n (i % 4) :: .n (4 + i) :: (List.range 8).map fun e => .n (4 + 8 * U.limbs + 8 * (i / 4) + e))

def putOk (m : Nat) : Bool :=
  runs p (U.put p.data.length m) (U.step 3) (.code U.signs) fun c f => noAsserts f &&
    (U.cells (p.data.length + 1)).zipIdx.all (fun e => c.post.contains (e.1, .inp (if e.2 % 4 < m then e.2 else 4 * U.limbs + e.2))) &&
    (1 :: 2 :: Loc.k 1 :: Loc.k 7 :: steady ++ eights.map (·.1) ++ (List.range (4 * U.limbs)).map fun i => Loc.v (8 + U.limbs + i / 4) (i % 4)).all (kept c)

def tailOk (x : Nat) : Bool :=
  let nD := p.data.length
  runs p (U.tail nD x) (U.step (if 4 < x then 4 else 5)) (if 4 < x then .code U.block else .inp (1 + 8 * U.limbs)) fun c f => f == U.tails.getD (min x 4 - 1) default &&
    (U.cells (nD + 2)).zipIdx.all (fun e => c.post.contains (e.1, .out e.2)) && [5, 9, 10, Loc.mxcsr].all (kept c) &&
    gives c [] [(Loc.k 1, .c 0), (Loc.k 2, .c 0)] &&
    if 4 < x then gives c [] [(7, .ptr (nD + 1) 32), (6, .ptr (nD + 2) 32), (2, .ptr (nD + 3) 8), (1, .c (.ofNat 64 (x - 4)))] && (4 :: eights.map (·.1)).all (kept c)
    else gives c [] ((4, .ptr nD 8) :: uppers)
def tailFnOk (m : Nat) : Bool :=
  let f := U.tails.getD (m - 1) default
  noAsserts f && f.nIn == 1 + 8 * U.limbs && (List.range (4 * U.limbs)).all fun i =>
    if i % 4 < m then callsOne f i (2 + i % 4) [.n 0, .n (1 + i), .c (U.bias.getD (i / 4) 0)] else f.outs[i]? == some (.n (1 + 4 * U.limbs + i))

def fnsOk : Bool := U.firstOk p && U.bodyFnOk && [1, 2, 3, 4].all (fun m => U.headFnOk m && U.tailFnOk m) &&
  (List.range' 1 16).all (U.putOk p) && (List.range' 1 32).all (U.bodyOk p)
/-- The counts from a on. -/
def countsOk (a n : Nat) : Bool := (List.range' a n).all fun x => U.headOk p x && U.tailOk p x
end Scanner

end NistP.GoSmall.Asm
