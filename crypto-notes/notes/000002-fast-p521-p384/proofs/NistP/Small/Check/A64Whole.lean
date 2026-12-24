import NistP.Small.Check.A64
import NistP.Small.Check.A64Only
import NistP.Small.Check.Wipe
import NistP.Small.Check.Split
import NistP.Small.Check.Early
/-! # The check of whole calls of machine_aarch64.S -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

def nine (a : Nat) : List Nat := List.range' a 9
def one (name : String) (ins : List Arg) (k : Nat) : List Lane := [{ name, ins, outs := [.data 0 (List.range k) 0] }]

/-- The widths and lanes of the bases on numbers. -/
def numbers (F : Field) : String → Option (Nat × List Lane)
  | "checkP" => some (1, one "check" [.data 0 [0], .data 0 (nine 1), .const F.p] 1)
  | "checkN" => some (1, one "check" [.data 0 [0], .data 0 (nine 1), .const F.n] 1)
  | "add" => some (9, one "add" [.data 0 (nine 0), .data 0 (nine 9)] 9)
  | "reduceN" => some (9, one "reduce" [.const F.n, .data 0 (nine 0)] 9)
  | "wmul" => some (9, one "mul" [.const F.n, .data 0 (nine 0), .data 0 (nine 9)] 9)
  | "status" => some (1, one "status" [.data 0 [0]] 1)
  | "invertP" => some (9, one "inverse" [.const F.p, .data 0 (List.range 9)] 9)
  | "invertN" => some (9, one "inverse" [.const F.n, .data 0 (List.range 9)] 9)
  | _ => none

def elems (ins : List (Nat × List Nat)) (c k : Nat) (e : Expr) : Lane := ⟨"", ins.map fun a => .elem a.1 a.2, [.elem c (List.range k) e], []⟩

/-- The lanes of a field of L limbs.  Products and sums have the class 8, which TWICE asks for, PLUS and MINUS have 4, and loose elements 1. -/
def fieldLanes (L : Nat) : String → List Lane
  | "set" => [⟨"set", [.data 0 (List.range 9)], [.elem 8 (List.range L) (.cast 0)], []⟩, ⟨"", [], [.elem 5 (List.range L) (.num 0)], (List.range 9).map (·, 0)⟩]
  | "get" => [⟨"id", [.elem 1 (List.range L)], [.data 0 (List.range 9) 0], []⟩]
  | "mul" | "mulw" => [elems [(4, List.range L), (1, List.range' L L)] 8 L (.mul (.var 0) (.var 1))]
  | "sqr" | "sqrw" => [elems [(1, List.range L)] 8 L (.mul (.var 0) (.var 0))]
  | "plus" => [elems [(1, List.range L), (1, List.range' L L)] 8 L (.add (.var 0) (.var 1))]
  | "minus" => [elems [(1, List.range L), (1, List.range' L L)] 8 L (.sub (.var 0) (.var 1)),
      { elems [(1, List.range' L L)] 8 L (.sub (.num 0) (.var 0)) with fixed := (List.range L).map (·, 0) }]
  | "neg" => [elems [(1, List.range L)] 1 L (.sub (.num 0) (.var 0))]
  | "openPlus" => [elems [(1, List.range L), (1, List.range' L L)] 4 L (.add (.var 0) (.var 1))]
  | "openMinus" => [elems [(1, List.range L), (1, List.range' L L)] 4 L (.sub (.var 0) (.var 1)),
      elems [(5, List.range L), (4, List.range' L L)] 4 L (.sub (.num 0) (.var 1))] ++
      if L = 8 then [elems [(8, List.range L), (8, List.range' L L)] 1 L (.sub (.var 0) (.var 1))] else []      -- LESS
  | _ => []

/-- P-384 in NEON takes a sum of three as a of MUL. -/
def lanes384 : String → List Lane
  | "mul" | "mulw" => [elems [(3, List.range 8), (1, List.range' 8 8)] 8 8 (.mul (.var 0) (.var 1))]
  | s => fieldLanes 8 s
/-- TWICE in NEON keeps w = H − σ in the place of H, and η in words: the class 9. -/
def lanes521 : String → List Lane
  | "wide" => [elems [(0, List.range 9)] 9 9 (.var 0)]
  | "narrow" => [elems [(9, List.range 9)] 8 9 (.var 0)]
  | "twice" =>
    let (σ, η, t, w) := (Expr.var 0, Expr.var 1, Expr.var 2, Expr.var 3)
    let e := w.sub t; let G := σ.mul e; let F := G.sub (w.mul w); let σ' := G.mul (e.mul e)
    let places := [8, 9, 8, 8].zipIdx.map fun c => (c.1, List.range' (9 * c.2) 9)
    [⟨"", places.map fun x => .elem x.1 x.2, (places.zip [σ', F.mul η, F.mul F, (F.mul (t.mul t)).sub σ']).map fun x => .elem x.1.1 x.1.2 x.2, []⟩]
  | "mull" | "mulq" | "mult" => fieldLanes 9 "mul"
  | "sqrl" => fieldLanes 9 "sqr"
  | s => ((links521.zipIdx.find? fun l => s!"chain{l.2}" == s).map fun l => [linkLane l.1]).getD (fieldLanes 9 s)

/-- The lanes of P-384 in six words, also where an argument is the constant zero. -/
def lanes384w : String → List Lane :=
  let on (k : Nat) (e : Expr) := (elems ((List.range k).map fun i => (0, List.range' (6 * i) 6)) 0 6 e).zeros
  fun
  | "set" => [⟨"set", [.data 0 (List.range' 0 9)], [.elem 0 (List.range 6) (.cast 0)], []⟩]
  | "join" => [⟨"id", [.elem 0 (List.range' 0 6)], [.data 0 (List.range 6) 0], []⟩]
  | "mul" | "mulw" => on 2 (.mul (.var 0) (.var 1))
  | "wide" => [elems [(0, List.range 6)] 9 8 (.var 0)]
  | "narrow" => [elems [(9, List.range 8)] 0 6 (.var 0)]
  | "double" => on 1 (.mul (.num 2) (.var 0))
  | "sqr" | "sqrw" => on 1 (.mul (.var 0) (.var 0))
  | "plus" => on 2 (.add (.var 0) (.var 1))
  | "minus" => on 2 (.sub (.var 0) (.var 1))
  | "neg" => on 1 (.sub (.num 0) (.var 0))
  | _ => []

/-- The dump with this word MODE: the flags DIT 8, SB 16 and PAIRS 256 of the processor. -/
def forMode (D : Dump) (mode : Nat) : Dump := { D with constants := D.constants.set 129 mode }

structure Setup where
  F : Field
  table : List Fn
  lanes : String → List Lane
  T : Scans
  le : Nat → Nat → Bool

def Setup.width (U : Setup) (i : Nat) : Nat := (U.table.getD i default).outs.length
def Setup.base (U : Setup) (i : Nat) : List Lane := let s := bases.getD i ""; ((numbers U.F s).map (·.2)).getD ((((links U.F.name).zipIdx.find? fun l => s!"link{l.2}" == s).map fun l => [l.1.lane]).getD (U.lanes s))

/-- INVERT on public data, for the instruction w modulo 2^64, and the step w/2^64 of the requests for code: from the loads of the input to the stores of the result. -/
def invertJob (p : Program) (D : Dump) (w : Nat) : Job :=
  let nD := p.data.length
  let i := decode (w % 2 ^ 64)
  { entry := (p.labels.lookup "Lm_INVERT_limbs").getD 0
    regions := [⟨nD, 8 * i.b, 8 * i.b + 320, false⟩, ⟨nD, 8 * slot 21, 8 * slot 21 + 72, true⟩, ⟨nD, 8 * scratchAt, 8 * scratchAt + 384, true⟩, ⟨nD + 1, 0, 72, false⟩, ⟨nD + 2, 448, 456, false⟩]
    aligns := [(nD + 2, 16, 0)]
    pre := [(.reg (xLoc 28), .ptr nD 0), (.reg (xLoc 1), .ptr (nD + 1) 0), (.reg (xLoc 2), .ptr nD (.ofNat 64 (8 * i.b))), (.reg (xLoc 4), .c (.ofNat 64 w)),
      (.reg (xLoc 25), .c (.ofNat 64 (Lag.groups (i.d / 2048)))), (.cell nD (scratchAt + 47), .inp 9),
      (.reg spLoc, .ptr (nD + 2) 0), (.cell (nD + 2) 56, .ptr (nD + 3) 0), (.reg (xLoc 24), .c (.ofNat 64 (w / 2 ^ 64)))] ++      -- code that is asked for
     
      (List.range 40).map (fun k => (.cell nD (i.b + k), .c (.ofNat 64 (D.constants.getD (i.b + k) 0)))) ++ (List.range 9).map fun k => (.cell (nD + 1) k, .inp k)
    nArg := 10, pub := List.range 10, outs := (xs 15 9).map .reg, steps := 0, uses := [] }

def ids (m : String) : Inv.Ids := ⟨43, 0, baseOf ("first" ++ m), baseOf ("pass" ++ m), baseOf ("tail" ++ m), baseOf ("over" ++ m), baseOf "high", baseOf "test", true⟩

/-- The units for the instructions listed, each with P or N. -/
def Setup.ready (U : Setup) (m : String) (c : Contract) : Ready := ⟨c, 10, 9, U.base (baseOf ("invert" ++ m))⟩
def Setup.exits (U : Setup) (l : List ((Nat × String) × Contract)) : List Ready := l.map fun x => U.ready x.1.2 x.2
def Setup.early (U : Setup) (p : Program) (D : Dump) (x : (Nat × String) × Contract) : Bool :=
  ["P", "N"].contains x.1.2 && Inv.early p (U.table.map some) (ids x.1.2) (Lag.groups U.F.passes - 1) (invertJob p D x.1.1) (p.labels.lookup "Lm_reduce_st") x.2
/-- Their contracts (a search). -/
def Setup.contracts (U : Setup) (p : Program) (D : Dump) (l : List (Nat × String)) : List ((Nat × String) × Contract) := l.map fun x =>
  (x, Inv.common p (invertJob p D x.1) (Inv.earlyPaths (ids x.2) (Lag.groups U.F.passes - 1)) (p.labels.lookup "Lm_reduce_st"))

/-- The public instructions INVERT in the programs, with the step that follows from the entry of the field (a search). -/
def publicInverts (p : Program) (F : Field) (l : List (List Nat)) : List (Nat × String) :=
  let asks := ((p.code.drop (call p F default).entry).findSome? fun i => match i.mn with | .a (.movw _ true 14 k 0) => some k | _ => none).getD 0
  (l.flatMap fun x => ((unroll 1 x.length (decodeAll x)).foldl (init := (asks, [])) fun (left, r) i =>      -- look-ups use up the count
    if i.code == 18 then (left - (i.n + 3) / 4 * 2 * (i.more / 2 ^ 35), r)
    else if i.code == 7 && i.n / 16 == 1 then
      (left, r ++ [(7 + 2 ^ 8 * i.n + 2 ^ 16 * i.d + 2 ^ 32 * i.a + 2 ^ 48 * i.b + 2 ^ 64 * (256 * min 3 ((left - 6) / Lag.groups F.passes)), if i.b = 0 then "P" else "N")])
    else (left, r)).2).eraseDups

/-- x18, FPCR and DIT are kept. -/
def keeps (dit : W) (c : Contract) : Bool :=
  (c.post.lookup (.reg (xLoc 18))).isNone && (c.post.lookup (.reg fpcrLoc)).isNone && [none, some (.c dit)].contains (c.post.lookup (.reg ditLoc))

/-- The word MODE, and the DIT of the caller. -/
abbrev Mode := Nat × W

abbrev Units := List (Job × List Nat × Judge)

/-- The units that the runs need, each run with the DIT of its caller (a search). -/
def findUnits (p : Program) (U : Setup) (rs : List Ready) (l : List (W × Run)) : Except String Units := do
  let known ← l.foldlM (fun known x => (·.2) <$> find p U.F x.1 x.2 known rs) #[]
  pure (known.toList.map fun u => (u.1, u.2.1, u.2.2.1))

/-- The units that further runs need (a search) -/
def findMore (p : Program) (U : Setup) (rs : List Ready) (us : Units) (d : Done) (l : List (W × Run)) : Except String Units := do
  let known ← l.foldlM (fun known x => (·.2) <$> find p U.F x.1 x.2 known rs) ((us.zip (d.uses.reverse.drop rs.length)).map fun u => (u.1.1, u.1.2.1, u.1.2.2, u.2)).toArray
  pure ((known.toList.drop us.length).map fun u => (u.1, u.2.1, u.2.2.1))

/-- The lanes of a base, also where an argument is the constant zero. -/
def Setup.zeros (U : Setup) (L : Lane) : List Lane := if L.name == "" && L.fixed.isEmpty then
  L :: ((List.range L.ins.length).filter fun i => L.ins[i]?.any fun | .elem c pos => c < 9 && pos.length == U.F.limbs | _ => false).map L.zeroed else [L]
def Setup.able (U : Setup) (L : Lane) (i : Nat) : Bool := L.name == "" && L.ins[i]?.any fun | .elem c pos => c < 2 && pos.length == U.F.limbs | _ => false
/-- A turn of STEP for a single column has two arguments that are zero. -/
def Setup.both (U : Setup) (L : Lane) : List Lane := if 9 ≤ L.ins.length then ((List.range L.ins.length).filter (U.able L)).flatMap fun i => ((List.range i).filter (U.able (L.zeroed i))).map (L.zeroed i).zeroed else []
def Setup.more (U : Setup) (i : Nat) : List Lane := ((U.base i).flatMap U.zeros).eraseDups

def Setup.test (U : Setup) (j : Judge) (t : Trie Fn) (f : Fn) : Option (List Lane × Fn) :=
  match j with
  | .look l => if l.all (Seek.eightOk U.T.limbs f) then some (l.map (Seek.lane U.T), f) else none
  | .chain .. => (Judge.test U.width U.more U.T j t f).map fun r => (r.1.flatMap fun L => U.zeros L ++ U.both L, r.2)
  | _ => Judge.test U.width U.more U.T j t f
def Setup.plan (U : Setup) (p : Program) (rs : List Ready) (l : Units) : Option Done := (Done.start U.table rs).units U.test p l

/-! ## PSTATE.DIT -/

def barrier (p : Program) (j : Nat) : Bool :=
  let mn (k : Nat) := p.code[k]?.map (·.mn)
  mn j == some (.a (.barrier .sb)) || mn j == some (.a (.barrier .dsb)) && mn (j + 1) == some (.a (.barrier .isb))

/-- Instruction r restores DIT; then come loads through the frame pointer and the stack pointer, and the return. -/
def leaves (p : Program) (r : Nat) : Bool :=
  (p.code[r]?.any fun i => i.mn matches .a (.msr .dit _)) && ((p.code.drop (r + 1)).dropWhile fun i => match i.mn with
    | .a (.ldp _ _ _ (.off 29 _)) | .a (.vldp _ _ _ (.off 29 _)) | .a (.addsub false false true 32 29 (.imm 0)) | .a (.ldp _ _ _ (.post 32 _)) | .a .nop => true
    | _ => false).head?.any (·.mn == .a .ret)

/-- The job of a call, with only the words ks of the memory in its precondition, and without program, tables, inputs and output unless all. -/
def lean (g : Call) (A : Abi) (nD : Nat) (ks : List Nat) (all : Bool) (steps : Nat) (uses : List Use) : Job :=
  let pre := (.reg A.sp, .ptr nD (.ofNat 64 g.stack)) :: A.args.zipIdx.map (fun e => (.reg e.1, .ptr (nD + 1 + e.2) 0)) ++ A.fixed.map (fun e => (.reg e.1, .c e.2)) ++
    (g.back A nD, .inp g.nArg) :: A.saved.zipIdx.map (fun e => (.reg e.1, .inp (g.nArg + 1 + e.2))) ++
    (let t := g.known; (ks.filter (· < memoryWords)).map fun k => (.cell (nD + 2) k, (t.get k).getD (.inp (g.atControl + 1 + k)))) ++
    if all then g.prog.zipIdx.map (fun e => (.cell (nD + 1) e.2, .c (.ofNat 64 e.1))) ++ Call.cells (nD + 3) g.tableAt g.tables ++ Call.cells (nD + 4) g.in0At (cellsOf g.in0) ++
      Call.cells (nD + 5) g.in1At (cellsOf g.in1) ++ Call.cells (nD + 6) (g.atControl + 1 + memoryWords) (cellsOf g.out) else []
  { entry := g.entry, regions := g.regions A nD, aligns := g.aligns A nD, pre, nArg := g.nArg, outs := if all then g.outs A nD else [], steps, uses
    pub := if g.secret then [] else pre.filterMap fun | (_, .inp i) => if i < g.nArg then some i else none | _ => none }

def reaches (p : Program) (job : Job) (j : Nat) (q : Contract × Fn → Bool) : Bool :=
  foundOk (fun _ => SmallBase.Asm.stepsTo p job (.code j) 10000000) fun n => (check p { job with steps := n }).any fun r => r.1.exit == .code j && q r

/-- pe and ps are the programs that have only the instructions that are early, or steady; DIT is restored at e. -/
def ditOk (p pe ps : Program) (d : Done) (g : Call) (ks : List Nat) (e : Nat) (m : Mode) (wipe : Bool) : Bool :=
  let A := aapcs m.2
  let nD := p.data.length
  let one (c : Contract) := c.post.lookup (.reg ditLoc) == some (.c 1)
  foundOk (fun _ => p.code.findIdx (·.mn == .a (.barrier (if m.1.testBit 4 then .sb else .dsb)))) (fun j =>
    barrier p j && reaches pe (lean g A nD [129] false 0 []) j fun r => d.calls r.2 && one r.1) &&
  reaches ps (lean g A nD ks true 0 d.uses.reverse) e fun r => d.calls r.2 && one r.1 && (!wipe || g.wipes A nD (deep g.toRun) r.1) &&
    r.1.post.lookup (.reg (xLoc 29)) == some (.ptr nD (.ofNat 64 (g.stack - 16)))

/-! ## A run in all modes

What lies between the entry and the end of a call does not depend on the mode.  It is checked once, as one more unit. -/

def extend (d : Done) (r : Contract × Fn) : Done := { d with uses := ⟨d.fns.size, r.1, r.2.nIn, r.2.outs.length⟩ :: d.uses, fns := d.fns.push r.2, same := .nil }

/-- What is asked of a run beside its function: whether out may lie on the inputs, whether all is cleared or only the cells named are written, and whether the order of DIT is checked. -/
structure Kind where
  (over wipes unwritten dit : Bool)
  bare : Bool := false      -- nothing but clearing
  also : List Nat := []      -- cells that are written beside T2

/-- Of the memory, T2 alone is written, and the cells also. -/
def confined (nD : Nat) (c : Contract) (also : List Nat := []) : Bool := c.post.all fun e =>
  let j := e.1.key / 2 - (nD + 2)
  e.1.key % 2 == 0 || e.1.key / 2 < nD + 2 || j % 1024 != 0 || slot 19 ≤ j / 1024 && j / 1024 < slot 19 + 9 || also.contains (j / 1024)

def Kind.holds (k : Kind) (p : Program) (g : Call) (dit : W) (c : Contract) : Bool :=
  keeps dit c && (!k.wipes || g.wipes (aapcs dit) p.data.length (deep g.toRun) c) && (!k.unwritten || confined p.data.length c k.also) &&
    (!k.bare || g.spares p.data.length c && zeroed (scratch (aapcs dit) false) c)

/-- The units for a kind of run -/
def Kind.units (k : Kind) (d : Done) : Done := if k.bare then { d with uses := d.uses.filter (·.nOut == 0) } else if k.wipes then d else d.plain

def store (p : Program) : Nat := (p.labels.lookup "Lm_STORE").getD 0

/-- What is found for a run: the job between entry and end, the function of the call, the words of the memory that matter, and where DIT is restored. -/
structure Body where
  job : Job
  fn : Fn
  words : List Nat
  back : Nat
  deriving Inhabited

/-- The whole call, on q. -/
def modeRuns (q p : Program) (d : Done) (k : Kind) (x : Body) (g : Call) (dit : W) : Bool :=
  let A := aapcs dit
  let nD := p.data.length
  let j := lean g A nD x.words true 0 d.uses.reverse
  foundOk (fun _ => ((stepsUntil q j (.code (store p))).getD 0, (stepsUntil q j (.inp g.nArg)).getD 0)) fun n =>
    (if k.over then check2 q j (nD + 6) [nD + 4, nD + 5] n.1 (n.2 - n.1) else check q { j with steps := n.2 }).any fun r =>
      d.calls r.2 && g.returns A nD r.1 && k.holds p g dit r.1 && (!k.wipes || zeroed (scratch A false) r.1) && r.2 == x.fn

/-- p0, p8 and p16 have the instructions that are offered in these modes. -/
def modePasses (p pe ps p0 p8 p16 : Program) (U : Setup) (d : Done) (k : Kind) (x : Body) (r : Run) (m : Mode) : Bool :=
  let g := call p U.F r
  (if m.1.testBit 3 then if m.1.testBit 4 then modeRuns p p d k x g m.2 else modeRuns p8 p d k x g m.2 else if m.1.testBit 4 then modeRuns p16 p d k x g m.2 else modeRuns p0 p d k x g m.2) &&
    (!(k.dit && m.1.testBit 3) || ditOk p pe ps d g x.words x.back m k.wipes)

/-- From the first instruction of the program to the first STORE or to END, and the function of the whole call (a search). -/
def findBody (p : Program) (U : Setup) (d : Done) (over : Bool) (r : Run) (dit : W) (all := false) : Except String Body := do
  let (g, A, nD) := (call p U.F r, aapcs dit, p.data.length)
  let label (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let j := g.job A nD 0 d.uses.reverse
  let some (S, _) := (j.init p).bind fun S => runG (j.cfg p) (d.reach p A g (label "next")) S (.init j S) | throw "entry"
  let sp := offset S spLoc
  let known (pl : Place) : Option (Place × Val) := (valueAt S pl).bind fun | .c v => some (pl, .c v) | .p b o => some (pl, .ptr b o) | .code j => some (pl, .code j) | _ => none
  let top := if U.F.name == "521" then 56 else 55      -- PAIRS
  let frame := (List.range' (sp / 8) top).filter (· != sp / 8 + 46) ++ List.range' (sp / 8 + 56) 3      -- code that is asked for, and how much of it
  let (apart, whole) := ([129], deep r != 16384)      -- routines use the stack below
  let regions := [⟨nD, if whole then 0 else sp, sp + 368, true⟩, ⟨nD, sp + 376, sp + 8 * top, true⟩, ⟨nD, sp + 448, sp + 472, true⟩] ++ ((0 :: apart.map (· + 1)).zip (apart ++ [memoryWords])).map (fun e => ⟨nD + 2, 8 * e.1, 8 * e.2, true⟩) ++
    (g.regions A nD).filter fun r => [1, 3, 4, 5].contains (r.base - nD)
  let pre := (([spLoc, xLoc 27, xLoc 28] ++ if whole then [xLoc 29] else []).map Place.reg ++ frame.map (Place.cell nD) ++ (List.range g.prog.length).map (Place.cell (nD + 1)) ++
    ((g.consts.map Prod.fst).filter (!apart.contains ·)).map (Place.cell (nD + 2))).filterMap known
  let later := if over then (((decodeAll g.prog).dropWhile (·.code != 3)).filter fun i => i.code == 10).flatMap fun i => List.range' i.a U.F.limbs else []      -- what GET reads behind the first STORE
  let y ← infer p { entry := label "next", stop := .at (label (if over then "STORE" else "END")), regions, aligns := g.aligns A nD, pre, uses := d.uses.reverse, pubAll := !g.secret
                    ins := if segments g.prog == [] then [] else (List.range' digitsAt 36).map (.cell (nD + 2))      -- words of digits are written in parts
                    only := some (Place.cell nD (sp / 8 + 48) :: (if all then List.range memoryWords else if over then List.range' (slot t0) 40 ++ later else g.memOut).map (Place.cell (nD + 2))) }
  let e := extend d (y.c, y.fn)
  let words := ((y.c.pre.filterMap fun | (.cell b k, _) => if b == nD + 2 then some k else none | _ => none) ++ 129 :: 169 :: g.memOut ++ if later.isEmpty then [] else later ++ g.consts.map (·.1)).eraseDups
  let j := lean g A nD words true 0 e.uses.reverse
  let some w := check p { j with steps := (stepsUntil p j (.inp g.nArg)).getD 0 } | throw "whole"
  pure ⟨{ y.job with uses := [] }, w.2, words, p.code.findIdx (!steady ·)⟩

/-- The units that are pieces of programs (a search), and their functions -/
def pieces (p : Program) (U : Setup) (d : Done) : List Nat := (d.uses.filter fun u => p.labels.lookup ("Lm_next" ++ U.F.name) == some u.c.entry).map (·.f)
def inner (d : Done) (l : List Nat) : Trie Fn := l.foldl (fun t i => ((d.same.get i).filter fun g => i < d.fns.size && callsBelow d.fns.size g.body).elim t (t.set i)) .nil

/-- In all the modes ms, the run computes h. -/
def runPasses (p pe ps p0 p8 p16 : Program) (U : Setup) (d : Done) (k : Kind) (run : Dump → Run) (D : Dump) (ms : List Mode) (h : Fn) : Bool :=
  let d := k.units d
  foundOk (fun _ => (findBody p U d k.over (run (forMode D (ms.headD default).1)) (ms.headD default).2).toOption.getD default) fun x =>
    (check p0 { x.job with uses := d.uses.reverse }).any fun r => (!k.dit || leaves p x.back) && d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      foundOk (fun _ => pieces p U d) (fun l => flatten ((inner d l).set d.fns.size r.2) (if l.isEmpty then 1 else 2) x.fn == some h) && d.calls h && ms.all fun m => modePasses p pe ps p0 p8 p16 U (extend d r) k x (run (forMode D m.1)) m

/-- The function of the run (a search). -/
def findRun (p : Program) (U : Setup) (d : Done) (k : Kind) (r : Run) (dit : W) : Except String Fn := do
  let d := k.units d
  let x ← findBody p U d k.over r dit
  let some r := check p { x.job with uses := d.uses.reverse } | throw "body"
  need "function" (flatten ((inner d (pieces p U d)).set d.fns.size r.2) (if (pieces p U d).isEmpty then 1 else 2) x.fn)

def secret : Kind := ⟨true, true, false, true, false, []⟩
def public' : Kind := ⟨false, false, false, false, false, []⟩
def digest : Kind := ⟨false, false, true, true, false, []⟩
def wiping : Kind := ⟨false, true, false, false, true, []⟩
def kind (D : Dump) (i : Nat) : Kind := if (D.run i).secret then secret else public'

/-! ## The runs that C writes as it goes -/

def state : List Nat := List.range' (slot t0) 40 ++ List.range' fieldAt (memoryWords - fieldAt)
def inState : Arg → Arg
  | .elem c l => .elem c (l.map (· + 40 - fieldAt)) | .data k l => .data k (l.map (· - slot t0)) | a => a
def writerRun (D : Dump) (prog : List Nat) : Run := { prog, consts := D.constants.zipIdx.map (·.swap), memIn := state, memOut := state }
def writerGiven : List Given := [0, 1, 2, 3].map fun i => .data 0 (number9 (slot i)) (10 + i)

def carry (U : Setup) (D : Dump) : List Arg := (List.range 4).map (fun k => Arg.data 0 (number9 (slot k))) ++
  (if U.F.name == "384w" then [0] else if U.F.limbs == 8 then [1, 0, 5] else [0, 5]).flatMap fun c => (List.range ((memoryWords - fieldAt) / U.F.limbs)).map fun e => inState (.elem c (D.form.element e))

/-- The functions hs of the runs of writer i. -/
def writerSteps (d : Done) (D : Dump) (i : Nat) (hs : List Fn) : List Step := ((D.pieces i).zip hs).map fun x => ⟨x.2, d.means, x.1.2.map inState⟩
def writerOk (U : Setup) (d : Done) (D : Dump) (i : Nat) (hs : List Fn) : Bool :=
  let s := writerSteps d D i hs
  hs.length == (D.pieces i).length && flowCheck U.le rawBase state.length writerGiven (carry U D) s noNeed (Expect.writer · D.consts i) &&
    flowCheck U.le rawBase state.length writerGiven (carry U D) (s.take 1) noNeed Expect.onCurve

def digestOk (U : Setup) (d : Done) (n : Nat) (h : Fn) : Bool := netCheck U.le d.means rawBase (Dump.bytesGiven 0 0 n) h [.data 0 [0], .data 0 (nine 1)] noNeed (digestTree n)

/-! ## The checks, for the modes ms -/
section
variable (p pe ps p0 p8 p16 : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode)

def guess (k : Kind) (run : Dump → Run) : Fn := (findRun p U d k (run (forMode D (ms.headD default).1)) (ms.headD default).2).toOption.getD default

def programPasses (i : Nat) : Bool := foundOk (fun _ => guess p U d D ms (kind D i) (·.run i)) fun h => runPasses p pe ps p0 p8 p16 U d (kind D i) (·.run i) D ms h && D.judged i U.le d.means h true
/-- The writers repeat their programs: each is checked once. -/
def writtenPasses : Bool := foundOk (fun _ => ((List.range 4).flatMap fun i => (D.pieces i).map (·.1)).eraseDups.map fun l => (l, guess p U d D ms public' (writerRun · l))) fun t =>
  t.all (fun x => runPasses p pe ps p0 p8 p16 U d public' (writerRun · x.1) D ms x.2) && (List.range 4).all fun i => ((D.pieces i).mapM (t.lookup ·.1)).any (writerOk U d D i)
def digestPasses (n : Nat) : Bool := foundOk (fun _ => guess p U d D ms digest (digestRun · n)) fun h =>
  D.constants.length ≤ slot 19 && runPasses p pe ps p0 p8 p16 U d digest (fun E => { digestRun E n with keeps := [] }) D ms h && digestOk U d n h
def wipePasses : Bool := foundOk (fun _ => guess p U d D ms wiping wipeRun) fun h => runPasses p pe ps p0 p8 p16 U d wiping wipeRun D ms h && h.outs == [.c 0]
end

/-- All the runs of a dump, in these modes. -/
def allRuns (D : Dump) (modes : List (Nat × W)) : List (W × Run) := modes.flatMap fun m =>
  let E := forMode D m.1
  ((List.range 19).map E.run ++ ((List.range 4).flatMap fun i => (E.pieces i).map (·.1)).eraseDups.map (writerRun E) ++ (List.range (E.form.size + 1)).map (digestRun E) ++ [wipeRun E]).map (m.2, ·)

/-- Where the check of the units fails. -/
def explain (p : Program) (U : Setup) (rs : List Ready) (us : Units) : IO Done := do
  let mut d := Done.start U.table rs
  for u in us do
    match d.unit U.test p u with
    | some e => d := e
    | none =>
      IO.eprintln s!"unit refused: {(where_ p u.1.entry).take 40} {(repr u.2.2).pretty.take 200}"
      let some e := d.unit U.test p (u.1, u.2.1, .nothing) | throw (IO.userError "the job fails")
      d := e
  IO.eprintln s!"{us.length} units, ok {d.ok}"
  return d

end NistP.Small.A64
