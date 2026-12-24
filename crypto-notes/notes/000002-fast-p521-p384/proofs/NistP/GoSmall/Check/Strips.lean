import NistP.GoSmall.Check.Blocks
/-!
# Units that work on runs of elements, block by block: what is checked of their code

A unit runs from entry to block, and then for each block of `width` elements from block to store (loads and arithmetic) and from store back to block
or out.  Its arguments are (w, d, a, b, n, period, pace) for kind 0, (w, d, a, b, n, flag) for kind 1 and (w, d, b, n, flag) for kind 2.
Bases: the stack, d, a, b, the spills.  Nothing here is trusted: GoSmall/Asm/Strips.lean proves what the checks give.
-/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

structure Strip where
  (entry block store planes width kind flag : Nat)
  single : Bool            -- for kinds 1 and 2: the first element of b serves all
  guard : Bool             -- the first part sets the flags of MXCSR
  frame : Bool             -- BP, a word and a return address lie below the return address
  second : Loc             -- the register that points to b
  spill : Nat × Nat        -- first word and count
  res : List Nat := []     -- the vector registers of the results at store
  fixed : List (Loc × W) := []
  onward : List Bool := []                 -- the branches from store back to block
  lane : Fn := default
  firstSteps : List Nat := []              -- for each value of the flags of MXCSR
  bodySteps : List Nat := []
  lastSteps : List Nat := []
  again : Nat := 0                         -- where blocks after the first begin, if words are kept
  kept : List Nat := []                    -- words among the spills that the first block makes of the single b, by keep
  keep : Fn := default
  lateSteps : Nat := 0
  lastFn : Fn := default                   -- what the last part computes if blocks follow
  settle : Nat := 0                        -- further steps before the return if the top bit of pace is set: stores to the first four spills

/-- The register is as before. -/
def same (c : Contract) (e : Loc × Val) : Bool := free c e.1 || c.post.contains (.reg e.1, e.2)

namespace Strip
variable (U : Strip) (nD : Nat)

def below : Nat := if U.frame then 3 else 0      -- in words
def sp : Val := .ptr nD (if U.frame then 8 else 0)
def count : Nat := 7 - U.kind
/-- The registers that move or follow from the arguments. -/
def tracked : List Loc := [7, U.second, 1] ++ (if U.kind = 2 then [] else [6]) ++ (if U.kind = 0 then [3, 9, 10, 12] else []) ++ if U.spill.2 = 0 then [] else [8]
def consts : List (Loc × Val) := U.fixed.map fun e => (e.1, .c e.2)
def mxcsr (i : Nat) : Val := if U.guard then .c 0x1fbf else .inp i
def rows (b n : Nat) (w : Bool) : List Region := (List.range U.planes).map fun k => ⟨b, 8 * (1032 * k), 8 * (1032 * k + n), w⟩
def cells (b n first : Nat) : List (Place × Val) := (List.range (n * U.planes)).map fun i => (.cell b (1032 * (i / n) + i % n), .inp (first + i))
def results : List Place := (List.range (U.width * U.planes)).map fun i => .reg (Loc.v (U.res.getD (i / U.width) 0) (i % U.width))

/-- Inputs: w, d, a, b, n, period, pace, BP, MXCSR. -/
def given : List Val := if U.kind = 0 then (List.range 7).map .inp else (if U.kind = 1 then [0, 1, 2, 3, 4] else [0, 1, 3, 4]).map .inp ++ [.c (.ofNat 64 U.flag)]
def first (mx : Nat) : Nat → Job :=
  Unit.job U.entry ((if U.frame then [⟨nD, 8, 24, true⟩] else []) ++ [⟨nD, 8 * U.below, 8 * (U.below + U.count + 1), false⟩])
    (regs [(rsp, .ptr nD (.ofNat 64 (8 * U.below))), (rbp, .inp 7), (Loc.mxcsr, if U.guard then .c (.ofNat 64 mx) else .inp 8)] ++
      U.given.zipIdx.map fun e => (.cell nD (U.below + 1 + e.2), e.1)) 8 (List.range 8) (U.tracked.map .reg) []
def firstRef : Fn :=
  ⟨8, [.op .shl (.n 1) (.c 3) (.c 0), .op .shl (.n 2) (.c 3) (.c 0), .op .shl (.n 3) (.c 3) (.c 0), .op .shl (.n 5) (.c 3) (.c 0),
    .op .add (.n 0) (.n 8) (.c 0), .op .add (.n 0) (.n 9) (.c 0), .op .add (.n 0) (.n 10) (.c 0), .op .add (.n 14) (.n 11) (.c 0),
    .op .sub (.n 5) (.c 1) (.c 0), .op .add (.n 0) (.c (.ofNat 64 (8 * U.spill.1))) (.c 0)],
   [.n 12, .n 14, .n 4] ++ (if U.kind = 2 then [] else [.n 13]) ++ (if U.kind = 0 then [.n 16, .n 14, .n 15, .n 6] else []) ++ if U.spill.2 = 0 then [] else [.n 17]⟩

/-- Inputs: MXCSR, BX, R12, CX, the block of a, the block of b. -/
def held : List (Loc × Val) := [(Loc.mxcsr, U.mxcsr 0), (rsp, U.sp nD), (U.second, .ptr (nD + 3) 0)] ++ (if U.kind = 2 then [] else [(6, .ptr (nD + 2) 0)]) ++
  (if U.kind = 0 then [(3, .inp 1), (12, .inp 2), (1, .inp 3)] else []) ++ (if U.spill.2 = 0 then [] else [(8, .ptr (nD + 4) 0)]) ++ U.consts
def wide (single : Bool) : Nat := if single then 1 else U.width
def ins : Nat := 4 + 2 * U.width * U.planes + U.kept.length
def body (single fence late : Bool) : Nat → Job :=
  Unit.job (if late then U.again else U.block) ((if U.frame then [⟨nD, 0, 8, true⟩] else []) ++ (if U.kind = 2 then [] else U.rows (nD + 2) U.width false) ++ (if late then [] else U.rows (nD + 3) (U.wide single) false) ++
      if U.spill.2 = 0 then [] else [⟨nD + 4, 0, 8 * U.spill.2, true⟩])
    (regs (U.held nD) ++ (if U.kind = 2 then [] else U.cells (nD + 2) U.width 4) ++ if late then U.kept.zipIdx.map fun e => (.cell (nD + 4) e.1, .inp (4 + 2 * U.width * U.planes + e.2))
      else U.cells (nD + 3) (U.wide single) (4 + U.width * U.planes))
    U.ins [1, 2, 3] (U.results ++ U.kept.map (.cell (nD + 4))) (if U.kind = 0 then [single, !fence] else [])
def bodyRef (single fence : Bool) : Fn :=
  let n := U.ins
  ⟨n, [.op .eqz (.n 1) (.c 0) (.c 0), .op (.ext 0 32) (.n 3) (.c 0) (.c 0), .op (.ext 0 32) (.n 2) (.c 0) (.c 0), .op .and (.n (n + 1)) (.n (n + 2)) (.c 0),
      .op (.ext 0 32) (.n (n + 3)) (.c 0) (.c 0), .op .eqz (.n (n + 4)) (.c 0) (.c 0), .op .eqz (.n n) (.c 0) (.c 0), .op .eqz (.n (n + 5)) (.c 0) (.c 0), .op .eqz (.n (n + 7)) (.c 0) (.c 0)],
    if U.kind = 0 then [.n (n + if single then 0 else 6), .n (n + if fence then 8 else 7)] else []⟩
/-- The function of a lane, on lane j. -/
def one (single : Bool) (j : Nat) : Fn :=
  let n := U.ins
  ⟨n, [.app 0 ((List.range U.planes).map (fun k => .n (4 + U.width * k + j)) ++
      (List.range U.planes).map fun k => .n (4 + U.width * U.planes + if single then k else U.width * k + j)) U.planes], (List.range U.planes).map fun k => .n (n + k)⟩
def bs : List Atom := (List.range U.planes).map fun k => .n (4 + U.width * U.planes + k)
/-- Function 1 on the single b; and function 2 with its results for the kept words. -/
def keeps : Fn := ⟨U.ins, [.app 1 U.bs U.kept.length], (List.range U.kept.length).map fun i => .n (U.ins + i)⟩
def after : Fn := ⟨U.ins, [.app 1 U.bs U.kept.length, .app 2 ((List.range (4 + 2 * U.width * U.planes)).map .n ++ (List.range U.kept.length).map fun i => .n (U.ins + i)) U.planes],
  (List.range U.planes).map fun k => .n (U.ins + U.kept.length + k)⟩
def table (f : Fn) : Trie Fn := ((Trie.nil.set 0 U.lane).set 1 U.keep).set 2 f
def door : Nat := if U.kept.isEmpty then U.block else U.again
def variants : List (Bool × Bool) := if U.kind = 0 then [(false, false), (false, true), (true, false), (true, true)] else [(U.single, false)]

/-- Inputs: CX, SI, the pointer to b, R9, R10, BP, the return address, the results, the block of d.  Case i ≤ width has i elements to go, and pace in the place of CX if the unit settles; width + 1 has more. -/
def moving : List (Loc × Val) := [(U.second, .inp 2)] ++ (if U.kind = 2 then [] else [(6, .inp 1)]) ++ if U.kind = 0 then [(9, .inp 3), (10, .inp 4)] else []
def settles (i : Nat) : Bool := i ≤ U.width && U.settle != 0
def last (i : Nat) (top : Bool) : Nat → Job :=
  Unit.job U.store ((if U.settles i then [⟨nD + 4, 0, 32, true⟩] else []) ++ ((if U.frame then [⟨nD, 16, 24, false⟩] else []) ++ ⟨nD, 8 * U.below, 8 * U.below + 8, false⟩ :: U.rows (nD + 1) U.width true))
    (regs ((if U.settles i then [(12, .inp 0), (8, .ptr (nD + 4) 0)] else []) ++ ([(rsp, U.sp nD), (7, .ptr (nD + 1) 0), (1, if i ≤ U.width then .c (.ofNat 64 i) else .inp 0)] ++ U.moving ++ U.consts)) ++
      (if U.frame then [(.cell nD 2, .inp 5)] else []) ++ (.cell nD U.below, .inp 6) :: U.results.zipIdx.map (fun e => (e.1, .inp (7 + e.2))) ++
      U.cells (nD + 1) U.width (7 + U.width * U.planes))
    (if i ≤ U.width then 7 + 2 * U.width * U.planes else 6) [0, 1, 2, 3, 4, 5] (if i ≤ U.width then [] else [.reg 1, .reg U.second] ++ if U.kind = 2 then [] else [.reg 6]) (if U.settles i then [!top] else if i ≤ U.width then [] else U.onward)
def lastRef : Fn :=
  ⟨6, [.op .add (.n 1) (.c (.ofNat 64 (8 * U.width))) (.c 0), .op .add (.n 2) (.c (.ofNat 64 (if U.kind ≠ 0 ∧ U.single then 0 else 8 * U.width))) (.c 0),
      .op (.borrow 64) (.n 7) (.n 4) (.c 0), .op .mux (.n 8) (.n 7) (.n 3)], [.n (if U.kind = 0 then 9 else 7)] ++ if U.kind = 2 then [] else [.n 6]⟩
def cases : List Nat := if U.width = 8 then [8, 9] else List.range (U.width + 2)

variable (p : Program)

def firstOk (mx steps : Nat) : Bool :=
  let nD := p.data.length
  runs p (U.first nD mx) steps (.code U.block) fun c f =>
    noAsserts f && c.post.contains (.reg Loc.mxcsr, U.mxcsr 8) && (if U.frame then c.post.contains (.cell nD 2, .inp 7) else same c (rbp, .inp 7)) &&
    U.tracked.zipIdx.all (fun e => c.post.contains (.reg e.1, .out e.2)) && ((rsp, U.sp nD) :: U.consts).all (fun e => c.post.contains (.reg e.1, e.2)) && sameFn .nil 0 f U.firstRef

def bodyOk (late : Bool) (v : Bool × Bool) (steps : Nat) : Bool :=
  let nD := p.data.length
  runs p (U.body nD v.1 v.2 late) steps (.code U.store) fun c f =>
    noApps f && (U.held nD).all (same c) && ([7, 1, 9, 10].all fun l => free c l || U.kind == 0 && l == 1) && (U.frame || free c rbp) &&
    U.results.zipIdx.all (fun e => c.post.contains (e.1, .out e.2)) && sameFn .nil 0 (conds f) (U.bodyRef v.1 v.2) &&
    ((List.range U.width).all fun j => let g := f.pick ((List.range U.planes).map (U.width * · + j)); sameFn (U.table g) 8 (if late then U.after else g) (U.one v.1 j)) &&
    (f.nIn == U.ins && U.kept.zipIdx.all (fun e => e.1 < U.spill.2 && (c.post.contains (.cell (nD + 4) e.1, .out (U.width * U.planes + e.2)) &&
        (!late || f.outs[U.width * U.planes + e.2]? == some (.n (4 + 2 * U.width * U.planes + e.2))))) &&
      (late || U.kept.isEmpty || sameFn (U.table default) 8 (f.pick (List.range' (U.width * U.planes) U.kept.length)) U.keeps))

def lastWith (i steps : Nat) (top : Bool) : Bool :=
  let nD := p.data.length
  let n := U.width * U.planes
  runs p (U.last nD i top) (steps + if top then U.settle else 0) (if i ≤ U.width then .inp 6 else .code U.door) fun c f =>
    free c Loc.mxcsr && (List.range n).all (fun j => c.post.contains
      (.cell (nD + 1) (1032 * (j / U.width) + j % U.width), .inp (7 + if j % U.width < i then j else n + j))) &&
    if i ≤ U.width then (if U.settles i then byTop f top else noAsserts f) && (if U.frame then c.post.contains (.reg rbp, .inp 5) else free c rbp) &&
      ((rsp, Val.ptr nD (.ofNat 64 (8 * U.below + 8))) :: uppers).all fun e => c.post.contains (.reg e.1, e.2)
    else f == U.lastFn && (U.frame || free c rbp) && ((rsp, U.sp nD) :: U.consts).all (same c) && free c 8 && (U.kind != 0 || free c 3 && free c 12 && same c (9, .inp 3) && same c (10, .inp 4)) &&
      c.post.contains (.reg 7, .ptr (nD + 1) (.ofNat 64 (8 * U.width))) &&
      ([1, U.second] ++ if U.kind = 2 then [] else [6]).zipIdx.all fun e => c.post.contains (.reg e.1, .out e.2)

def lastOk (i steps : Nat) : Bool := U.lastWith p i steps false && (!U.settles i || U.lastWith p i steps true)

def lastFnOk : Bool :=
  let f := U.lastFn
  wfBody f.nIn f.body && f.nIn == 6 && sameFn .nil 0 (f.pick (if U.kind = 2 then [1] else [1, 2])) U.lastRef &&
    (List.range' (U.width + 1) 1032).all fun x => holdsAt f 0 (.ofNat 64 x) 0 [.ofNat 64 (x - U.width)]

def shapeOk : Bool :=
  (U.width == 4 || U.width == 8) && U.kind ≤ 2 && (U.second == 2 || U.second == 6 && U.kind == 2) && U.lane.outs.length == U.planes && (noAsserts U.lane && noApps U.keep && (U.kept.isEmpty || U.single && U.kind != 0)) &&
    (1032 * U.planes ≤ U.spill.1 && (U.settle == 0 || U.kind == 0 && 4 ≤ U.spill.2)) && 0 < U.planes && U.fixed.all fun e => !(Loc.mxcsr :: rsp :: rbp :: U.tracked).contains e.1

/-- The lane of a copy. -/
def latter (n : Nat) : Fn := ⟨2 * n, [], (List.range n).map fun k => .n (n + k)⟩
/-- The unit lies at the label and has this form. -/
def formed (label : String) (planes width kind flag : Nat) (single guard : Bool) (spill : Nat × Nat) (lane : Fn) : Bool :=
  p.labels.lookup label == some U.entry && ((U.planes, U.width, U.kind, U.flag) == (planes, width, kind, flag) && (U.single, U.guard, U.frame) == (single, guard, guard)) && U.spill == spill && U.lane == lane

def startOk : Bool := allWith (fun m => U.firstOk p (0x1f80 + m)) (List.range (if U.guard then 64 else 1)) U.firstSteps
def ok : Bool := U.shapeOk && U.startOk p && (U.lastFnOk && allWith (U.lastOk p) U.cases U.lastSteps) && (allWith (U.bodyOk p false) U.variants U.bodySteps && (U.kept.isEmpty || U.bodyOk p true (true, false) U.lateSteps))
end Strip

end NistP.GoSmall.Asm
