import NistP.Small.Check.X86
import NistP.Small.Check.Invert52
import NistP.Small.Check.Stub
import NistP.Small.Check.Settle
import NistP.Small.Check.Pace
import Isa.Layer
/-! # BASE and TIMES: routines as units of the machine -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

inductive Coords where | jac | hom deriving DecidableEq, Repr, Inhabited

/-- A row of routines.h for BASE or TIMES: w words to a coordinate; with point it multiplies a given point, else G. -/
structure Routine where
  name : String
  index : Nat
  w : Nat
  point : Bool
  form : Coords
  stack : Nat
  used : Nat := stack      -- of these bytes, those that it uses
  pub : Bool := false      -- for public numbers, on fastp_run_open384; its point is affine
  paced : Option Nat := none      -- the bits of PACE that it finds in K0
  lost : List Loc := []      -- registers that System V keeps and the routine does not
  choice : Option Nat := none      -- the word CHOICE, if the handler reads it: it loads as many KiB from the tables as the top byte says
  kept : List Loc := [21, 22, 23]      -- places that are no registers
  mx : Option (BitVec 64) := some 0x1fbf      -- MXCSR, if its theorem asks for it
  deriving Repr, Inhabited, DecidableEq

def sigOf (p : Program) (name : String) (args : List (Nat × Bool)) (stack : Nat) (kept : List Loc) : Sig :=
  { entry := (p.labels.lookup name).getD 0, args := args.map fun a => ⟨8 * a.1, a.2⟩, stack, «alias» := false, clears := false, mx := some 0x1fbf, kept }

/-- The conversions in the handlers -/
structure Parts where
  scalar : Fn
  limbs : Fn
  words : Fn
def Parts.trie (l : Parts) : Trie Fn := ((Trie.nil.set 1 l.scalar).set 2 l.limbs).set 3 l.words

namespace Routine
variable (r : Routine)

def label : String := if r.pub then (if r.point then "open times" else "open base") else if r.point then "times" else "base"
def ins : Nat := if r.point then (if r.pub then 3 else 4) else 1
def sig (p : Program) : Sig := { sigOf p r.name ([((3 * r.w), true), (r.w, false)] ++ if r.point then [((r.ins - 1) * r.w, false)] else []) r.used r.kept with k0 := r.paced.map (.ofNat 64), lost := r.lost, mx := r.mx }
def use (p : Program) : Sym.Use := ⟨0, { (r.sig p).contract p.data.length false with pub := if r.pub then List.range (r.w * r.ins) else [] }, r.w * r.ins, (3 * r.w)⟩

def nArg : Nat := if r.point then 38 else 11
/-- The pages that the handler probes, and its own words -/
def top : Nat := (r.stack / 4096 + 1) * 4096 + 24

/-- The handler for the instruction w % 2^64, with w / 2^64 in K0 if the routine is paced.  Inputs: ok, the scalar (ten words), the coordinates of the point. -/
def job (p : Program) (F : Field) (w : Nat) : Job :=
  let (nD, i, top) := (p.data.length, decode (w % 2 ^ 64), r.top)
  let at' (l : Loc) (k : Nat) : Place × Val := (.reg l, .ptr (nD + 1) (.ofNat 64 (8 * k)))
  let point := if r.point then List.range 3 else []
  let apart := if i.b = i.d then [] else point
  { entry := (p.labels.lookup ("Lu_" ++ (if r.pub then "open384" else if F.ifma then F.name else if F.words = 6 then "plain384" else "plain521") ++ "routine")).getD 0
    regions := [⟨nD, 0, top, true⟩, ⟨nD, top, top + 8, false⟩, ⟨nD, top + 40, top + 48, false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 80, false⟩, ⟨nD + 1, 8 * (scratchAt + 48), 8 * (scratchAt + 133), true⟩] ++
      r.choice.toList.flatMap (fun c => [⟨nD + 1, 1352, 1360, false⟩] ++ if c / 2 ^ 56 = 0 then [] else [⟨nD, top + 8, top + 16, false⟩, ⟨nD + 2, 0, c / 2 ^ 56 * 1024, false⟩]) ++
      apart.map (fun j => ⟨nD + 1, 8 * i.b + 80 * j, 8 * i.b + 80 * j + 72, false⟩) ++ (List.range 3).map fun j => ⟨nD + 1, 8 * i.d + 80 * j, 8 * i.d + 80 * j + 72, true⟩
    aligns := [(nD, 16, 0)]
    pre := [(.reg 4, .ptr nD (.ofNat 64 top)), (.reg Loc.mxcsr, .c 0x1fbf), at' 14 0, at' 8 scratchAt, at' 7 i.d, at' 6 i.a, at' 2 i.b, (.reg 1, .c (.ofNat 64 (r.index - (r.pub && r.point).toNat))), (.reg 3, .c (if r.point then 1 else 0)),
      (.cell nD (top / 8), .inp r.nArg), (.cell nD (top / 8 + 5), .inp 0)] ++ r.choice.toList.flatMap (fun c => (.cell (nD + 1) 169, .c (.ofNat 64 c)) :: if c / 2 ^ 56 = 0 then [] else (.cell nD ((top + 8) / 8), .ptr (nD + 2) 0) :: (List.range (c / 2 ^ 56 * 16)).map fun k => (.cell (nD + 2) (8 * k), .inp (r.nArg + 2 + k))) ++ (if F.ifma then [(.reg (Loc.k 0), if r.paced.isSome then .c (.ofNat 64 (w / 2 ^ 64)) else .inp (r.nArg + 1))] else []) ++ (List.range 10).map (fun k => (.cell (nD + 1) (i.a + k), .inp (1 + k))) ++
      point.flatMap fun j => (List.range 9).map fun k => (.cell (nD + 1) (i.b + 10 * j + k), .inp (11 + 9 * j + k))
    nArg := r.nArg, pub := if r.pub then List.range r.nArg else [], outs := (List.range 27).map fun k => .cell (nD + 1) (i.d + 10 * (k / 9) + k % 9), steps := 0, uses := [r.use p] }

/-- Functions: 0 the routine, 1 the scalar or 1, 2 its words from ours, 3 ours from its words. -/
def fn : Fn :=
  let a := r.nArg + r.w * r.ins
  ⟨r.nArg, .app 1 (Inv.nodes 0 10) r.w :: (if r.point then (if r.pub then [11, 20] else [11, 20, 29]).map fun j => .app 2 (Inv.nodes j 9) r.w else []) ++
    .app 0 (Inv.nodes r.nArg (r.w * r.ins)) (3 * r.w) :: [0, 1, 2].map fun j => .app 3 (Inv.nodes (a + r.w * j) r.w) 9, Inv.nodes (a + (3 * r.w)) 27⟩

def handlerOk (p : Program) (F : Field) (l : Parts) (c : Nat × Contract) : Bool :=
  Inv.along p (r.job p F c.1) [] none (us := [r.use p]) fun x => x.1 == c.2 && noAssert x.2.body && x.2.nIn == r.nArg && sameFn l.trie 2 x.2 r.fn
/-- The contracts for the instructions in these runs (a search) -/
def handlers (p : Program) (F : Field) (l : List Run) : List (Nat × Contract) :=
  ((l.flatMap fun g => ((decodeWords g.prog).filter fun w => w % 256 == (if r.point then 32 else 31) && (w / 256 % 256 == 6) == r.pub).map (· + if r.paced.isSome then 2 ^ 64 * (g.consts.lookup 119).getD 0 else 0)).eraseDups).map fun w => (w, Inv.common p (r.job p F w) [[]] none [r.use p])

/-- With all that the handler leaves in the scratch as further results, for runs whose memory is settled -/
def wide (p : Program) (F : Field) (w : Nat) (left : List Place) : Job := let j := r.job p F w; { j with outs := j.outs ++ left }
def wideOk (p : Program) (F : Field) (l : Parts) (c : Nat × List Place × Contract) : Bool :=
  Inv.along p (r.wide p F c.1 c.2.1) [] none (us := [r.use p]) fun x => x.1 == c.2.2 && noAssert x.2.body && x.2.nIn == r.nArg && 27 ≤ x.2.outs.length && sameFn l.trie 2 (x.2.pick (List.range 27)) r.fn
def wides (p : Program) (F : Field) (l : List Run) : List (Nat × List Place × Contract) := (r.handlers p F l).map fun x =>
  let left := x.2.post.filterMap fun | (.cell b k, .any) => if b = p.data.length + 1 then some (.cell b k) else none | _ => none
  (x.1, left, Inv.common p (r.wide p F x.1 left) [[]] none [r.use p])

def lane : Lane := { name := r.label, ins := [.data 0 [0], .data 0 (List.range' 1 9)] ++ if r.point then [11, 20, 29].map fun j => .data 0 (List.range' j 9) else []
                     outs := (List.range 3).map fun j => .data 0 (List.range' (9 * j) 9) j }
def ready (c : Contract) : Ready := ⟨c, r.nArg, 27, [r.lane]⟩
def wideReady (c : Nat × List Place × Contract) : Ready := ⟨c.2.2, r.nArg, 27 + c.2.1.length, [r.lane]⟩

/-- The values of PACE in run i where the bits of mask, which the routines see, are those of v; v itself if there is none -/
def pacesAt (D : Dump) (mask v i : Nat) : List Nat :=
  let l := ((D.highs i).flatMap fun h => List.range' (16 * h) 16).filter fun u => !(i < 99 && routed (D.run i)) || u &&& mask == v
  if l = [] then [v] else l
/-- The values from 32 on in the runs that no set changes -/
def higher (i : Nat) : List Nat := ((if 99 ≤ i then [6, 22, 14, 30] else []) ++ (if i ∈ [3, 8] ∨ 100 ≤ i then [2, 18] else []) ++ if i ∈ [3, 7, 8, 11] ∨ 100 ≤ i then [16] else []).flatMap fun h => List.range' (16 * h) 16
/-- The values of PACE in groups that compute alike -/
def groups (one : Bool) (l : List Nat) : List (List Nat) := if one then l.map ([·]) else ((List.range 16).map fun m => l.filter fun v => v / 2 % 8 + v / 128 % 2 * 8 == m).filter (· ≠ [])
/-- The runs k + i, i in l, with their values of PACE; those in one have a handler for each value. -/
def each (one : List Nat) (paces : Nat → List Nat) (k : Nat) (l : List Nat) : List (List Nat × Nat) := l.flatMap fun i => (groups (one.contains (k + i)) (paces (k + i))).map (·, i)

/-- CHECK against a bound that is no constant.  Inputs: ok, the number, the bound. -/
def boundJob (p : Program) (w : Nat) : Job :=
  let (nD, i) := (p.data.length, decode w)
  { entry := (p.labels.lookup "Lu_check").getD 0, regions := [⟨nD, 0, 8, false⟩, ⟨nD, 40, 48, true⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 72, false⟩, ⟨nD + 1, 8 * i.b, 8 * i.b + 72, false⟩], aligns := []
    pre := [(.reg 4, .ptr nD 0), (.reg 6, .ptr (nD + 1) (.ofNat 64 (8 * i.a))), (.reg 2, .ptr (nD + 1) (.ofNat 64 (8 * i.b))), (.cell nD 0, .inp 19), (.cell nD 5, .inp 0)] ++
      (List.range 9).flatMap fun k => [(.cell (nD + 1) (i.a + k), .inp (1 + k)), (.cell (nD + 1) (i.b + k), .inp (10 + k))]
    nArg := 19, pub := [], outs := [.cell nD 5], steps := 0, uses := [] }
def boundRef : Fn :=
  let o (a b : Nat) : Stmt := .op .or (.n a) (.n b) (.c 0)
  ⟨19, (List.range 9).map (fun i => .op (.borrow 64) (.n (1 + i)) (.n (10 + i)) (if i = 0 then .c 0 else .n (18 + i))) ++
    [.op .sbb (.c 0) (.c 0) (.n 27), o 1 9, o 3 29, o 5 30, o 7 31, o 2 4, o 6 33, o 8 34, o 32 35, .op .mux (.n 36) (.n 28) (.c 0), .op .and (.n 0) (.n 37) (.c 0)], [.n 38]⟩
def boundOk (p : Program) (c : Nat × Contract) : Bool := Inv.along p (boundJob p c.1) [] none fun x => x.1 == c.2 && noAssert x.2.body && x.2.nIn == 19 && sameFn .nil 0 x.2 boundRef
def boundFound (p : Program) (l : List Run) : List (Nat × Contract) :=
  ((l.flatMap fun g => (decodeWords g.prog).filter fun w => w % 256 == 1 && 170 ≤ (decode w).b).eraseDups).map fun w => (w, Inv.common p (boundJob p w) [[]] none)
def boundReady (c : Contract) : Ready := ⟨c, 19, 1, [{ name := "check", ins := [.data 0 [0], .data 0 (List.range' 1 9), .data 0 (List.range' 10 9)], outs := [.data 0 (List.range 1) 0] }]⟩

/-- END behind a routine clears further down. -/
def belowFound (p : Program) (F : Field) (l : List Run) : List (Nat × Contract) := (((l.filter fun g => g.secret && routed g).map depth).eraseDups).map fun d =>
  (d, { Inv.common p (sweepJob p F d).1 [[]] (sweepJob p F d).2 with aligns := [(p.data.length, 16, 0)] })
def belowOk (p : Program) (F : Field) (c : Nat × Contract) : Bool := Inv.lined p p.data.length (sweepJob p F c.1).1 (sweepJob p F c.1).2 c.2 && c.2.pub.isEmpty

/-! ## The stubs: stub 1000 k + v runs the run with number k with v in the word PACE -/

/-- The stub of Check/Stub; without tables, nothing is copied or cleared for them -/
def body (field : String) (k : Nat) (F : Form) (g : Run) : String :=
  let l := (Stub.body field k F g).splitOn "\n"
  let (a, b) := (l.idxOf s!"L{field}_{k}_tables:", l.idxOf s!"  jne L{field}_{k}_tables")
  "\n".intercalate (if g.tables = 0 then (l.take (a - 1) ++ l.drop (b + 1)).erase "  rep stosq" else l)
/-- For each number: the field, the curve, the program and the values of PACE -/
def file (l : List (Nat × String × Dump × Nat × List Nat)) : String :=
  "#include \"fastp_asm.h\"\n/* Written by Routine.file. */\n" ++ String.join (l.flatMap fun (k, field, D, i, vs) => vs.map fun v => let n := Stub.name field (1000 * k + v)
    Stub.lines [s!"FASTP_TEXT {n}", s!"FASTP_FUNC {n}", s!"movl ${v}, %r11d", s!"jmp L{field}_{k}"] ++ (if v = vs.headD 0 then body field k D.form (D.run i) else "") ++ Stub.lines [s!"FASTP_END {n}"])

def room (g : Run) : Nat := Stub.stack g - 16384 + depth g
def stub (p : Program) (field : String) (k : Nat) (g : Run) : Sig := { Stub.sig p field k g with stack := room g }
/-- The routines align their frames to 64 bytes: k is the floor of the stack modulo 64. -/
def ordered (p : Program) (g : Sig) (k : Nat) : Bool := Strict.checkOrderAt Isa.Core.Instr.isLfence p g 64 k 100000000 true
def named (p : Program) (name : String) (g : Sig) : Bool :=
  g.stack % 16 == 0 && g.stack < 2 ^ 32 && g.args.length ≤ 6 && p.labels.lookup name == some g.entry && p.forSecrets g.entry

end Routine
end NistP.Small.X86
