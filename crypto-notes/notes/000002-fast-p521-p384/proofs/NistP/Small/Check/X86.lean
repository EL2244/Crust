import NistP.Small.Check.Ifma
import NistP.Small.Check.Expect
import NistP.Small.Check.Refs
import NistP.Small.Check.Split
import NistP.Small.Check.X86Call
import NistP.Small.Check.Early
import NistP.Small.Check.Wipe
import NistP.Kernel.Written
/-! # Where the units of machine_x86_64.S are cut (a search; nothing here is trusted) -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- The rounds of gen/rounds.go: results, and the two factors. -/
def twiceRounds : List (String × String × String) := [("ee G u tt", "H-s-t H-s-t H-s t", "H-s-t s H-s t"), ("s eta t H", "G G-u G-u G-u", "ee eta G-u tt")]
def stepRounds : List (String × String × String) := [("ne I me _", "n b-a-D m _", "e b-a-D e _"), ("rr IH d _", "ne+me-w I+I w+w-me-me _", "ne+me-w b+a+a+D+D b-a-D _"),
  ("Er EE dI _", "rr-IH-IH rr-IH-IH d+d _", "ne+me-w rr-IH-IH I _"), ("D EEE Nn z", "Er+Er+dI+dI EE Er+dI+dI z", "d rr-IH-IH w+w-me-me EE"), ("e a w b", "e x Er+Er+dI+dI v", "EEE z Nn+EE z")]
def roundsOf (unit : String) := if unit == "twice" then twiceRounds else stepRounds

def terms (s : String) : List (Bool × String) := ((s.replace "-" "+-").splitOn "+").map fun t => (t.startsWith "-", t.replace "-" "")

/-- One product of a round: its base, lane, the names that it takes, and its factors. -/
structure Product where
  base : String
  lane : Nat
  names : List String
  a : List (Bool × String)
  b : List (Bool × String)

def products (unit : String) (i : Nat) : List Product :=
  let r := (roundsOf unit).getD i default
  if r.2.2 == "" then [] else
  (((r.2.1.splitOn " ").zip (r.2.2.splitOn " ")).zipIdx.filter (·.1.1 != "_")).map fun x =>
    ⟨s!"{unit}{i}_{x.2}", x.2, ((terms x.1.1 ++ terms x.1.2).map (·.2)).eraseDups, terms x.1.1, terms x.1.2⟩
written compiled allProducts : List Product := (List.range 2).flatMap (products "twice") ++ (List.range 5).flatMap (products "step")
def Product.expr (x : Product) : Expr :=
  let sum (l : List (Bool × String)) := l.tail.foldl (fun e t => (if t.1 then Expr.sub else .add) e (.var (x.names.idxOf t.2))) (.var (x.names.idxOf (l.headD default).2))
  .mul (sum x.a) (sum x.b)
/-- The factors of round i for avx2521, which forms them apart: base, side, lane and terms.  A sum that was a first factor in one of the two rounds before is read as (k, lane). -/
def factors (unit : String) (i : Nat) : List (String × Nat × Nat × List (Bool × String)) :=
  let l := roundsOf unit
  let first (j : Nat) := (l.getD j default).2.1.splitOn " "
  ([first i, (l.getD i default).2.2.splitOn " "].zipIdx.flatMap fun (s, side) => s.zipIdx.filterMap fun (t, lane) => if t == "_" || t == "" then none else
    let kept := ([0, 1].filterMap fun k => (((List.range i).reverse.take 2).find? (· % 2 == k)).bind fun j => if (first j).contains t && (terms t).length > 1 then some s!"({k}{(first j).idxOf t}" else none).head?
    some (s!"{unit}{i}_{if side = 0 then "a" else "b"}{lane}", side, lane, kept.elim (terms t) fun n => [(false, n)]))
written compiled allFactors : List (String × List (Bool × String)) := ((List.range 2).flatMap (factors "twice") ++ (List.range 5).flatMap (factors "step")).map fun x => (x.1, x.2.2.2)
/-- The columns of STEP: register and place -/
def others : List (String × Nat × Int) := [("x", 11, 0), ("v", 11, -1), ("n", 12, 0), ("m", 12, 1)]

/-- A sum as signs and numbers of names, in the order in which these occur. -/
def shape {α : Type} [BEq α] (l : List (Bool × α)) : List (Bool × Nat) := l.map fun t => (t.1, (l.map (·.2)).eraseDups.idxOf t.2)
written compiled sums : List (List (Bool × Nat)) := (([(false, 0), (false, 1)] :: allProducts.flatMap fun x => [shape x.a, shape x.b]).filter (·.length > 1)).eraseDups
def sumExpr (l : List (Bool × Nat)) : Expr := l.tail.foldl (fun e t => (if t.1 then Expr.sub else .add) e (.var t.2)) (.var 0)

written compiled linears : List (String × List (Bool × Nat)) := sums.zipIdx.map fun x => (s!"linear{x.2}", x.1)

/-- The first ones are defined (Field.fns), the others are cut out of the code. -/
written compiled bases : List String := ["checkP", "checkN", "reduceP", "reduceN", "mont", "wmul", "sum", "get", "add", "status", "set", "mul", "sqr", "plus", "minus", "negate"] ++ Ifma.bases ++ allProducts.map (·.base) ++ ["begin", "beginSquare", "finish"] ++ linears.map (·.1) ++ allFactors.map (·.1)
def baseOf (s : String) : Nat := bases.idxOf s

def rax := 0
def rcx := 1
def rdx := 2
def rbx := 3
def rsp := 4
def rbp := 5
def rsi := 6
def rdi := 7

export Ifma (width521)

def Field.avx2 (F : Field) : Bool := F.name == "avx2384" || F.name == "avx2521"

/-- Secret tables have the low halves of four limbs first, then the high ones. -/
def Field.halves (F : Field) : Bool := F.avx2 || F.name == "mulx384"

def Field.scans (F : Field) : Scans :=
  match F.name with
  | "ifma521" | "ifma128521" => ⟨11, fun _ i j => (i / 8 * 11 + j) * 8 + i % 8, 0, 1, (List.range 11).map fun k => .ofNat 64 (2 ^ (width521 k + 1) - 2)⟩
  | "ifma384" | "ifma128384" => ⟨8, fun _ i j => (i / 8 * 8 + j) * 8 + i % 8, 0, 1, [0x20002fffffffd, 0x1fffffffffffe, 0x2fffcfffffffb, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd, 0x2fffffffffffd]⟩
  | _ => ⟨F.limbs, fun _ i j => (i / 4 * F.limbs + j) * 4 + i % 4, 0, 0, []⟩

/-- In lanes: class 0 comes out of products and sums, 100 goes into products, and the others lie between. -/
def rank (c : Nat) : Nat := if c = 0 then 0 else if c < 100 then 1 else 2
def Field.le (F : Field) (c d : Nat) : Bool := if F.ifma then Ifma.le F.limbs c d else if F.lanes ≠ 0 then rank c ≤ rank d else F.limbs == 6 || c == d || c != 200 && d != 200 && d != 0

def Field.width (F : Field) (b : Nat) : Nat :=
  match bases.getD b "" with
  | "checkP" | "checkN" | "status" => 1
  | "add" | "reduceP" | "reduceN" | "wmul" | "mont" | "sum" => 9
  | "get" => if F.name == "mulx384" then 6 else 9
  | "begin" | "beginSquare" => 33
  | s => ((Ifma.link F.limbs s).map (·.out.2)).getD F.limbs

def Field.allLanes (F : Field) (p n : Nat) (b : Nat) : List Lane :=
  let L := F.limbs
  let nine (i : Nat) := Arg.data 0 (List.range' i 9)
  let el (c i : Nat) := Arg.elem c (List.range' i L)
  let number (name : String) (ins : List Arg) (w : Nat) : List Lane := [{ name, ins, outs := [.data 0 (List.range w) 0] }]
  let plain (l : List (List Nat × Nat)) (e : Expr) : List Lane := l.flatMap fun c => Lane.zeros { name := "", ins := c.1.zipIdx.map fun x => el x.1 (L * x.2), outs := [.elem c.2 (List.range L) e] }
  let (wide, top, low) := if F.lanes ≠ 0 then (1, 1, 0) else if L = 9 then (1, 1, 1) else (0, 0, 0)
  if let some l := (if F.ifma then Ifma.lanes L (bases.getD b "") else none) then l else
  match bases.getD b "" with
  | "checkP" => number "check" [.data 0 [0], nine 1, .const p] 1
  | "checkN" => number "check" [.data 0 [0], nine 1, .const n] 1
  | "status" => number "status" [.data 0 [0]] 1
  | "add" => number "add" [nine 0, nine 9] 9
  | "reduceP" => number "reduce" [.const p, nine 0] 9
  | "reduceN" => number "reduce" [.const n, nine 0] 9
  | "wmul" => number "mul" [.const n, nine 0, nine 9] 9
  | "set" => [{ name := "set", ins := [nine 0], outs := [.elem 0 (List.range L) (.cast 0)] }]
  | "get" => number "id" [el top 0] (F.width b)
  | "mul" => plain [([wide, wide], low)] (.mul (.var 0) (.var 1))
  | "sqr" => plain [([wide], low)] (.mul (.var 0) (.var 0))
  | "plus" => plain [([top, top], low)] (.add (.var 0) (.var 1))
  | "minus" => plain [([top, top], low)] (.sub (.var 0) (.var 1))
  | "negate" => plain [([0], 0)] (.sub (.num 0) (.var 0))
  | "begin" => Lane.zeros { name := "", ins := [el 1 0, el 1 L], outs := [.elem 200 (List.range 33) (.mul (.var 0) (.var 1))] }
  | "beginSquare" => [{ name := "", ins := [el 1 0], outs := [.elem 200 (List.range 33) (.mul (.var 0) (.var 0))] }]
  | "finish" => [{ name := "", ins := [.elem 200 (List.range' 0 33)], outs := [.elem 1 (List.range L) (.var 0)] }]
  | s => (linears.filter (·.1 == s)).flatMap (fun x =>
      let k := (x.2.map (·.2)).eraseDups.length
      plain [(.replicate k 1, 1)] (sumExpr x.2)) ++
    (allFactors.filter (·.1 == s)).flatMap (fun x => plain [(.replicate (x.2.map (·.2)).eraseDups.length 1, 0)] (sumExpr (shape x.2))) ++
    (allProducts.filter (·.base == s)).flatMap fun x => plain [(x.names.map fun n => if (others.lookup n).isSome then 1 else 0, 0)] x.expr

/-- Lanes of the bases that are defined or in the table. -/
def Field.baseLanes (F : Field) (p n : Nat) (t : List (Option Fn)) (b : Nat) : List Lane :=
  if [0, 1, 2, 3, 5, 7].contains b || (t.getD b none).isSome then F.allLanes p n b else []

abbrev Made := Except String (List (Found × List Nat × Judge))

def need {α : Type} (what : String) (o : Option α) : Except String α := match o with | some x => pure x | none => throw s!"no {what}"
def run (r : Loc) (n : Nat) (step : Nat := 8) (first : Int := 0) : List Watch := (List.range n).map fun (k : Nat) => .mem r (first + step * k)
def ins (c : Contract) (r : Loc) (n : Nat) (step : Nat := 8) (first : Int := 0) : Except String (List Nat) :=
  (List.range n).mapM fun (k : Nat) => need s!"input {r} {first + step * k}" (inputAt c r (first + step * k))
def const (S : St) (r : Loc) : Nat := match S.regs.get r with | some (.c v) => v.toNat | _ => 0
def offset (S : St) (r : Loc) : Nat := match S.regs.get r with | some (.p _ v) => v.toNat | _ => 0
def after (p : Program) (i : Nat) (q : Instr → Bool) : Nat := i + (p.code.drop i).findIdx q
def storesAt (r : Nat) (i : Instr) : Bool := match i.ops with | .mem a :: .v .. :: _ => a.base == some r | _ => false
def flags : List Loc := [Loc.cf, Loc.zf, Loc.sf, Loc.of]

namespace Ifma
def label (p : Program) (F : Field) (n : String) : Nat := (p.labels.lookup ("Lu_" ++ F.name ++ n)).getD 0
def isCall (x : Instr) : Bool := x.mn == .s .call
/-- The registers that the stores from i on write to the planes at RDI -/
def stored (p : Program) (F : Field) (i : Nat) : List Nat := (List.range F.limbs).map fun k =>
  ((p.code.drop i).findSome? fun x => match x.ops with | [.mem a, .v r _] => if a.base == some rdi && a.disp.toNat == 4800 * k then some r else none | _ => none).getD 0
/-- The registers in which the shared product leaves its columns: those whose low bits MUL stores. -/
def columns (p : Program) (F : Field) (lanes : Nat) : List Nat :=
  let i := after p (label p F s!"mul{lanes}_both") isCall + 1
  let j := after p i (storesAt rdi)
  let from' := ((p.code.drop i).take (j - i)).foldl (init := (List.range 32).map some) fun o x => match x.ops with
    | .v d _ :: r => o.set d (if [.v .vpsrlq, .v .vpbroadcastq].contains x.mn then none else r.findSome? fun | .v s _ => o.getD s none | _ => none)
    | _ => o
  (stored p F j).map fun r => (from'.getD r none).getD 0
/-- Where the pieces of a loop begin, and where the last one ends -/
def cuts (p : Program) (F : Field) (loop : Nat) : List Nat :=
  let i := label p F (if loop = 1 then "step_loop" else "twice_free")
  let e := after p i fun x => x.mn == .s .dec || x.mn == .s .sub
  i :: (((p.code.zipIdx.drop i).take (e - i)).filterMap fun x => if isCall x.1 then some (x.2 + 1) else none) ++ [e]
/-- Where the shared product asks whether to wait -/
def fence (p : Program) (F : Field) (lanes : Nat) : Nat := label p F s!"product{lanes}_free" - 4
def status (p : Program) : Nat := after p ((p.labels.lookup "Lu_leavenarrow").getD 0) (·.mn == .s .add) - 1
def raisesAt (p : Program) (F : Field) : Nat := after p (label p F "twice") fun x => x.ops.head?.any (· matches .v ..)
/-- A straight piece for turns.py: name, beginning, end, the registers that point to elements, those that are kept, and results in registers -/
structure Stretch where
  name : String
  (start stop : Nat)
  own : List Loc
  keep : List Loc := []
  want : List Loc := []
  back : Nat := 0      -- where the routine returns to in which it begins
def vector (x : Instr) : Bool := x.ops.any (· matches .v ..)
/-- Loops in three pieces (up to the end of the first turn, a turn, what follows), and blocks of elements -/
def stretches (p : Program) (F : Field) : List Stretch :=
  let label := label p F
  let narrow := F.lanes == 2
  let step (i : Nat) (r : List Loc) := after p i fun x => [.s .dec, .s .sub, .s .add].contains x.mn && r.any fun r => x.ops.head? == some (.r r 64) || x.ops.head? == some (.r r 32)
  let loops : List Stretch := (if narrow then [("twice", [9, rdi]), ("step", [9, 11, 13])] else [("twice8", [9, rdi]), ("step8", [9, 11, 13])]).flatMap fun (n, own) =>
    let loop := label (n ++ "_loop")
    let stop := step loop [10, rcx, 11]
    let last := after p stop (·.ops == [.label (.code loop)]) + 1
    [⟨n ++ "_first", after p ((label (n ++ "_asked")).max (label n)) vector, stop, own, [], [], 0⟩, ⟨n ++ "_turn", loop, stop, own, [], [], 0⟩,
      ⟨n ++ "_last", last, after p last fun x => !(vector x || isCall x || x.ops.head?.any fun o => o matches .k .. | .r 0 _), own, [], [], 0⟩]
  let block (n : String) (lanes : Nat) (own : List Loc) : Stretch :=
    let i := label (n ++ "_block") + if lanes = 8 then 0 else 3
    let stop := after p i fun x => storesAt rdi x || x.mn == .s .cmp && x.ops.head? == some (.r rcx 64)
    ⟨n, i, stop, own, if own.length = 1 then [] else [rbx], (List.range lanes).flatMap fun l => (stored p F stop).map (Loc.v · l), 0⟩
  let chord (n : String) : Stretch := ⟨n, label (n ++ "_block"), step (label (n ++ "_block")) [rdi], [rdi, rsi, rdx, 9, 10, 12, 13], [rbx], [], 0⟩
  (loops ++ if narrow then [block "sqr" 2 [rsi], block "mul" 2 [rsi, rdx], block "sum" 2 [rsi, rdx], chord "chord"] else
    [block "sqr4" 4 [rsi], block "sqr8" 8 [rsi], chord "chord4", chord "chord8"].flatMap fun (x : Stretch) =>      -- cut where products ask PACE for a fence
      let calls : List (Nat × Nat) := ((p.code.zipIdx.drop x.start).take (x.stop - x.start)).filterMap fun ((y, i) : Instr × Nat) => match y.ops with | [.label (.code t)] => if isCall y then some (i + 1, after p t fun z => z.ops.any (· matches .k 0)) else none | _ => none
      (((x.start, 0) :: calls.map fun c => (after p c.2 (·.mn == .s .lfence) + 1, c.1)).zip (calls.map (·.2) ++ [x.stop])).zipIdx.map fun ((s, stop), j) =>
        { x with name := s!"{x.name}_{j}", start := s.1, stop, back := s.2, keep := if j = 0 then x.keep else rax :: x.keep, want := if j = calls.length then x.want else [] }).filter fun x => label "set" < x.start
/-- The name, with what tells the cases apart: RBX, and registers that point to the same place -/
def Stretch.named (x : Stretch) (F : Field) (rbx : Nat) (ptr : Loc → Option (Nat × Nat)) : String :=
  F.name ++ x.name ++ (if x.keep.contains X86.rbx && rbx ≠ 0 then "+" else "") ++ (if (x.own.filterMap ptr).Nodup || x.own == [9, rdi] then "" else "=")
end Ifma

def rule (p : Program) (F : Field) (g : Call) (parts : Bool) (i : Nat) (S : St) (_ : List Use) (straight := if F.ifma then Ifma.stretches p F else []) : Option Made :=
  let nD := p.data.length
  let at' (n : String) (d : Nat := 0) := (p.labels.lookup ("Lu_" ++ n)).any (· + d == i)
  let top := (List.range 24).map (g.stack / 8 - ·)
  let make (own drop : List Loc) (stop : Stop) (must outs : List Watch) (j : Contract → Except String Judge) (whole : List (Loc × Nat) := []) (pre : List (Place × Val) := []) (shift := 0) : Option Made := some do
    let drop := drop ++ whole.map (·.1)
    let x ← infer p { entry := i, stop, regions := whole.zipIdx.map (fun e => ⟨nD + e.2, 0, e.1.2, false⟩), pre := pre ++ whole.zipIdx.map (fun e => (.reg e.1.1, .ptr (nD + e.2) (.ofNat 64 shift))), ins := must, outs := some outs, like := some (hints nD S own (drop ++ flags) top (List.range 80)), keepOnly := false }
    pure [(x, [], ← j x.c)]
  let one (b : String) (a : List Nat) (w : Nat) : Judge := .wrap [] [⟨baseOf b, a, w⟩]
  let w := const S 11
  let m := if offset S rdx == 0 then "P" else "N"
  let ok : Watch := .mem rsp 40
  let L := F.limbs
  let step := if F.lanes = 0 then 8 else 8 * 600
  let p3 := (F.name.drop 4).toString
  -- on secrets the element zero is a constant, since it clears the others
  let set (_ : Unit) (outs : List Watch := run rdi L step) : Option Made := (make [rdi] [] .ret (run rsi 9) outs (whole := [(rsi, 80)]) fun c => do pure (one "set" (← ins c rsi 9) L)).map fun r => do
    if !g.secret then return ← r
    let z ← infer p { entry := i, regions := [⟨nD, 0, 80, false⟩], pre := (.reg rsi, .ptr nD 0) :: (List.range 9).map (.cell nD ·, .c 0), outs := some [],
                      like := some (hints nD S [rdi] (rsi :: flags) top []), keepOnly := false }
    pure ((z, [], .nothing) :: (← r))
  -- with parts, also the piece before the first reduction, from which a base is cut
  let cut (first : String) (outs : List Watch) (mk : Stop → List Watch → String → Option Made) (outs' : List Watch) (b : String) : Option Made :=
    let reduce := (p.labels.lookup "Lu_reduce").getD 0
    if parts then (mk .ret outs' b).bind fun r => (mk (.at reduce) outs first).map fun q => do pure ((← r) ++ (← q)) else mk .ret outs' b
  -- the entry in the lowest lanes, with its sign
  let signed (outs : List Watch) := make [rdi] [15, 11, rax] (.at (after p i fun x => x.mn == .v .vpermq || x.mn == .v .vpalignr)) ((List.range L).map (.reg <| Loc.v · 0) ++ run 13 1) outs (whole := [(13, 8)]) fun c => do
    pure (.sign (← ins c 13 1).head! (16 * const S rcx) (← (List.range L).mapM fun j => need "lane" (inputIn c (Loc.v j 0))) (baseOf "negate") 0 16)
  if at' "check" then make [rsi] [] .ret (ok :: run rsi 9) [ok] fun c => do pure (one ("check" ++ m) ((← ins c rsp 1 8 40) ++ (← ins c rsi 9)) 1)
  else if at' "load" 11 then
    make [rdi, rsi] [] .ret [] (run rdi 9) fun c => do
      let cells := c.pre.filterMap fun | (.cell b k, .inp v) => some (b, k, v) | _ => none
      let src := (c.regions.filter fun r => !r.w && r.hi - r.lo == const S rcx).map (·.base)
      let l := ((cells.filter (src.contains ·.1)).mergeSort (·.2.1 ≤ ·.2.1)).map (·.2.2)
      pure (.load ((List.range (const S rcx)).map fun j => (l.getD (j / 8) 0, 8 * (j % 8))))
  else if at' "load_copy" then
    make [rdi] [] .ret (.reg rbx :: run rsi 9) (run rdi (cellsOf (const S rcx))) (whole := [(rsi, 72)]) fun c => do pure (.store (← need "ok" (inputIn c rbx)) (← ins c rsi 9) (const S rcx) (packing 8 (const S rcx)))
  else if at' "wadd" then make [rdi, rsi, rdx] [] .ret [] (run rdi 9) fun c => do pure (one "add" ((← ins c rsi 9) ++ (← ins c rdx 9)) 9)
  else if at' "reduce" then make [rdi, rsi] [] .ret [] (run rdi 9) fun c => do pure (one ("reduce" ++ m) (← ins c rsi 9) 9)
  else if at' "wmul" then 
    cut "mont" (run rdi 9) (fun stop outs b => make [rdi] [15] stop (run rdi 9 ++ run rsi 9) outs (whole := [(rsi, 80)]) fun c => do pure (one b ((← ins c rdi 9) ++ (← ins c rsi 9)) 9)) (run rdi 9) "wmul"
  else if at' "invert" || at' "invert52" || at' "invert128" then make [] [] .ret (run rsi 9) (run 14 9 8 (8 * (w / 65536 % 2048))) fun _ => pure .nothing
  else if at' "digits" 3 then
    let n := const S rcx
    let (k, read) := if n ≠ 1 then (9, 9) else (w / 2 ^ 56 / 64 + 1, (w / 2 ^ 56 / 8 + 1) / 8 + 1)      -- of one column: the words that hold its places, as in tapeFn
    make [rdi] [] .ret (run rsi read ++ run rdi ((n + 3) / 4 + 1)) (run rdi ((n + 3) / 4 + 1)) (whole := [(rsi, 8 * read)]) fun c => do pure (.digits (← ins c rsi k) n (w / 2 ^ 48 % 256) (w / 2 ^ 56) (packing 4 n) (if n = 6 ∧ F.words = 6 then some false else none))      -- pick reads these in 15 bits, across words
  else if at' (F.name ++ "windows_block") && offset S rdi == 2000 then
    let n := const S rcx
    make [rdi] [] .ret (run rsi 10) (run rdi (n / 4)) (whole := [(rsi, 80)]) fun c => do pure (.windows (← ins c rsi 9) n (packing 4 n))
  else if at' (F.name ++ "_end") || at' "leave" || at' "leave128" || i == Ifma.status p then
    make [] [rcx] (.at (i + 2)) [.mem rsp 32] [.reg rax] (whole := [(rsp, 40)]) fun c => do pure (one "status" (← ins c rsp 1 8 32) 1)
  else if F.name == "mulx521" && !(at' "scan521x_half") then
    let cells (r : Loc) (d : Int := 0) : List Watch := (List.range 9).map fun (j : Nat) => .mem r (d + 8 * (j % 3 * 4 + j / 3))
    let inp (c : Contract) (w : List Watch) : Except String (List Nat) := w.mapM fun
      | .mem r d => need s!"input {r} {d}" (inputAt c r d) | .reg l => need s!"input {l}" (inputIn c l) | _ => throw "watch"
    let pending : List Watch := (grid 3 3).map (fun x => .reg (Loc.v (8 + x.1) x.2)) ++ (grid 8 3).map fun x => .mem 14 (8 * (scratchAt + 88 + 4 * x.1 + x.2))
    let work := (grid 12 4).filterMap fun x => if x.1 = 5 then none else some (Loc.v x.1 x.2)
    let work := 15 :: work
    let waits := (S.regs.get 15).any fun | .p .. => true | _ => false
    let dest : List (Place × Val) := [(.reg 15, if waits then .ptr nD 8 else .c 0)]      -- not at 0, so that the test sees an address
    let begin (b : String) (srcs : List Loc) := make srcs (work ++ [rax, rbx, rcx, rdx, rdi, 8, 9, 10, 11, 12, 13]) .ret [] (pending ++ if waits then cells 15 else []) (pre := dest) fun c => do
      let last ← if waits then inp c pending else pure []
      pure (.wrap [] (⟨baseOf b, ← srcs.flatMapM fun r => inp c (cells r), 33⟩ :: if waits then [⟨baseOf "finish", last, 9⟩] else []))
    let body (b : String) := make [rdi, rsi, rdx] (work ++ [rcx, 15, 11, rax]) (.at (after p i fun x => x.mn == .s .dec && x.ops == [.r rcx 64])) [] (cells rdi) fun c => do
      pure (one b ((← inp c (cells rsi)) ++ (← inp c (cells rdx))) 9)
    let term (x : Instr) : Option (Bool × Int) := match x.mn, x.ops with
      | .v .vmovdqu, [.v 0 256, .mem a] | .v .vpaddq, [.v 0 256, _, .mem a] => if a.base == some rcx then some (false, a.disp.toInt) else none
      | .v .vpsubq, [.v 0 256, _, .mem a] => if a.base == some rcx then some (true, a.disp.toInt) else none
      | _, _ => none
    if at' "product521x" then begin "begin" [rsi, rbp]
    else if at' "square521x" then begin "beginSquare" [rsi]
    else if at' "finish521x" && waits then make [] work .ret [] (cells 15) (pre := dest) fun c => do pure (one "finish" (← inp c pending) 9)
    else if at' "add521x_element" then body "plus"
    else if at' "sub521x_element" then body "minus"
    else if at' "set521x" then set () (cells rdi)
    else if at' "get521x" then make [rdi, rsi] [] .ret [] (run rdi 9) fun c => do pure (one "get" (← inp c (cells rsi)) 9)
    else if at' "scan521x_element" && const S rdx == 1 then signed (cells rdi)
    else if p.code[i + 1]?.any fun x => x.mn == .v .vmovdqu && (term x).isSome then
      let stop := after p i fun x => x.mn == .s .call || x.mn == .s .jmp
      let l := ((p.code.drop i).take (stop - i)).filterMap term
      let to := match p.code[i]?.map (·.ops) with | some [_, .mem a] => a.disp.toInt | _ => 0
      make [rcx] (work ++ [rsi, rbp, 15]) (if p.code[stop]?.any (·.mn == .s .jmp) then .ret else .at (stop + 1)) [] (cells rcx to) fun c => do
        pure (one s!"linear{sums.idxOf (shape l)}" (← (l.map (·.2)).eraseDups.flatMapM fun d => inp c (cells rcx d)) 9)
    else none
  else if F.lanes = 0 then
    let body (b : String) (srcs : List Loc) := make (rdi :: srcs) ([rax, rbx, rcx, rdx, rbp, rsi, 8, 9, 10, 11, 12, 13, 15].filter (!srcs.contains ·) ++ (grid 16 4).map fun x => Loc.v x.1 x.2) .ret [] (run rdi L) fun c => do
      pure (one b (← srcs.flatMapM (ins c · L)) L)
    if at' "product384x" then body "mul" [rsi, rbp]
    else if at' "square384x" then body "sqr" [rsi]
    else if at' "plus384x" then body "plus" [rsi, rdx]
    else if at' "minus384x" then body "minus" [rsi, rdx]
    else if at' s!"set{p3}x" then set ()
    else if at' s!"get{p3}x" then make [rdi, rsi] [] .ret [] (run rdi F.words) fun c => do pure (one "get" (← ins c rsi L) F.words)
    else if at' s!"scan{p3}x_half" then
      let size := const S 10
      make [] [15, 11, rax, rbx, rcx, rdx, rdi, 12, rbp] (.at ((p.labels.lookup s!"Lu_scan{p3}x_element").getD 0)) (run rsi (L * size) ++ run 13 1) ((grid 4 L).map fun x => .reg (if L = 6 then Loc.v (x.2 + 6 * (x.1 / 2)) (x.1 % 2) else Loc.v x.2 x.1))
        (whole := [(rsi, 8 * L * size), (13, 16)]) (pre := [(.reg rbp, .c (.ofNat 64 (const S rbp)))]) fun c => do
          let t ← ins c rsi (L * size)
          let d ← ins c 13 1
          pure (.look ((List.range (min 4 (const S rbp))).map fun j => ⟨L * j, d.head!, 16 * j, size, t, none, 16⟩))
    else if at' s!"scan{p3}x_element" && const S rdx == 1 then signed (run rdi L)
    else none
  else
    let avx2 := F.avx2
    let put (i : Nat) := after p i fun x => x.mn == .s .call && x.ops == [.label (.code ((p.labels.lookup s!"Lu_{F.name}put").getD 0))]
    let stores (i : Nat) := after p i fun x => storesAt rdi x || x.mn == .s .cmp && x.ops.head? == some (.r rcx 64)
    let label (n : String) := (p.labels.lookup ("Lu_" ++ F.name ++ n)).getD 0
    -- a round begins after the call of the round before; in TWICE on IFMA before the stores of that call, as it takes results from registers
    let round (unit : String) : Option Made :=
      let loop := label (unit ++ "_loop")
      let early := unit == "twice" && !avx2
      let back := match S.mem.getCell nD (offset S rsp / 8) with | some (.code j) => j | _ => 0
      let stop := if avx2 then put (label "mul") else stores (label "mul_loaded")
      let inside := early && i == stop
      let k := if inside then back else if early && i == label "twice" + 3 then loop else if early then 0 else i
      if k < loop || k > loop + 1500 then none else
      let calls := ((p.code.zipIdx.drop loop).takeWhile (·.1.mn != .s .ret)).filterMap fun x => if x.1.mn == .s .call then some (x.2 + 1) else none
      let at1 := (loop :: calls).idxOf k
      let r := if inside && at1 == 2 then 0 else at1
      let l := if inside && at1 == 2 && const S 10 == 1 then [] else products unit r
      let names := (roundsOf unit).flatMap (·.1.splitOn " ")
      let out := if L = 8 && !avx2 then 8 else 0
      if l.isEmpty then none else
      make [9, 11, 12] ([15, rax, rsi, rdx, rbp, 8, 13] ++ (if inside then [rsp, rdi, 9] else [rcx, rdi]) ++ if inside && at1 == 2 then [] else [10]) (.at stop) []
        ((l.map (·.lane) ++ (List.range 4).filter (!(l.map (·.lane)).contains ·)).flatMap (fun j => (List.range L).map fun k => .reg (Loc.v (out + k) j)) ++
          if early then (List.range 4).flatMap fun (j : Nat) => run 9 L step (64 + 8 * j) else [.all 9])
        (pre := if inside then [(.reg rsp, .ptr nD 0), (.cell nD 0, .code back), (.reg 9, .ptr (nD + 1) 0), (.reg rdi, .ptr (nD + 1) (.ofNat 64 (offset S rdi - offset S 9)))] else []) fun c => do
          pure (.most (← l.mapM fun x => do
            pure ⟨baseOf x.base, ← x.names.flatMapM fun n => match others.lookup n with
              | some (r, a) => ins c r L step (8 * a)
              | none => if inside && names.idxOf n / 4 != r then (List.range L).mapM fun k => need n (inputIn c (Loc.v (out + k) (names.idxOf n % 4))) else ins c 9 L step (8 * names.idxOf n), L⟩))
    let ten := (grid 4 L).map fun x => Watch.reg (Loc.v x.2 x.1)
    let four (own : List Loc) (stop : Nat) (outs : List Watch) (b : String) (args : Contract → Nat → Except String (List Nat)) :=
      make own [rcx, 15, 11, rax, rdi, 9, 10, 12, 13, 8, rbp] (.at stop) [] outs fun c => do
        pure (.wrap [] (← (List.range 4).mapM fun j => do pure ⟨baseOf b, ← args c j, F.width (baseOf b)⟩))
    let block (b : String) (lanes stop : Nat) (wide : Bool) (to := Ifma.stored p F stop) :=
      make [rsi, rdx] [rcx, 15, 11, rax, rdi, Loc.k 7, 9, 10, 13, rbp] (.at stop) [] ((List.range lanes).flatMap fun l => to.map (.reg <| Loc.v · l)) fun c => do
        pure (.wrap [] (← (List.range lanes).mapM fun (j : Nat) => do
          pure ⟨baseOf b, (← ins c rsi L step (8 * j)) ++ (← ins c rdx L step (if wide then 8 * j else 0)), L⟩))
    let held (c : Contract) (regs : List Nat) (k : Nat) := regs.mapM fun r => need "register" (inputIn c (Loc.v r k))
    -- from registers to registers
    let between (b : String) (lanes stop : Nat) (from' to : List Nat) (pre : List (Place × Val)) :=
      make [] ([rcx, 15, 11, rdi, rsi, rdx, rbx, Loc.k 7, 9, 10, 13, rbp] ++ if pre = [] then [rax] else [rsp]) (.at stop) [] ((List.range lanes).flatMap fun l => to.map (.reg <| Loc.v · l)) (pre := pre) fun c => do
        pure (.wrap [] (← (List.range lanes).mapM fun j => do pure ⟨baseOf b, ← held c from' j, L⟩))
    let back := match S.regs.get rsp with | some (.p b o) => (match S.mem.getCell b (o.toNat / 8) with | some (.code j) => j | _ => 0) | _ => 0
    let called := [(Place.reg rsp, Val.ptr nD 0), (.cell nD 0, .code back)]
    let regs (kind : Nat) := if kind = 1 then Ifma.columns p F 4 else List.range' (8 * kind) 8
    -- results are stored at the elements from first on
    let piece (loop : Nat) (l : List Ifma.Piece) (first : Nat) (stop : Nat) (pre : List (Place × Val) := []) : Option Made :=
      let d := if loop = 0 then rdi else 9
      let to (kind k : Nat) : List Watch := if kind = 0 then run d L step (8 * (first + k)) else (regs kind).map (.reg <| Loc.v · k)
      let rest (kind : Nat) := if l.any (·.kind == kind) then ((List.range 4).filter fun k => !l.any fun x => x.kind == kind && x.lane == k).flatMap (to kind) else []
      make (if loop = 0 then [rdi] else [9, 11, 13]) ([15, rsi, rdx, rbp, rcx, rbx, 10, if pre = [] then rax else rsp] ++ if loop = 0 then [11, 9, 13] else [rdi]) (.at stop) []
        (l.flatMap (fun x => to x.kind x.lane) ++ (List.range 4).flatMap rest) (pre := pre) fun c => do
          pure (.most (← l.mapM fun x => do
            pure ⟨baseOf x.base, ← x.vars.flatMapM fun v => match v.1 with
              | .held kind k => held c (regs kind) k
              | .named s => match Ifma.others.lookup s with
                | some (r, a, _) => ins c r L step (8 * a)
                | none => ins c d L step (8 * Ifma.place (Ifma.rounds loop) s), L⟩))
    let turn (loop : Nat) : Option Made :=
      let cuts := Ifma.cuts p F loop
      let (j, k) := (cuts.idxOf i, cuts.idxOf back)
      if j + 1 < cuts.length then piece loop (Ifma.pieces L loop j) (4 * (j - 1)) (if j + 2 < cuts.length then Ifma.fence p F 4 else cuts.getD (j + 1) 0)
      else if L = 8 && i == label "product4_free" && k < cuts.length then piece loop (Ifma.products loop (k - 1)) 0 back called else none
    let mul (lanes : Nat) : Option Made :=
      let return' := after p (label s!"mul{lanes}_both") Ifma.isCall + 1
      if L = 8 then if i == label s!"product{lanes}_free" && back == return' then between "mul" lanes back (List.range' 16 16) (Ifma.columns p F lanes) called else none
      else if i == label s!"mul{lanes}_block" + (if lanes = 4 then 3 else 0) then block "mul" lanes (Ifma.fence p F lanes) (const S rbx != 0) (Ifma.columns p F lanes)
      else if i == return' then between "carry" lanes (stores i) (Ifma.columns p F lanes) (Ifma.stored p F i) [] else none
    let chord (lanes : Nat) : Option Made :=
      let start := label s!"chord{lanes}_block"
      let last := after p start fun x => x.mn == .s .add && x.ops.head? == some (.r rdi 64)
      let cuts := start :: (((p.code.zipIdx.drop start).take (last - start)).filterMap fun x => if Ifma.isCall x.1 then some (x.2 + 1) else none)
      let regs (kind : Nat) := if kind = 1 then Ifma.columns p F lanes else List.range' (8 * kind) 8
      let reg (s : String) := ((Ifma.chordAt.lookup s).map (·.1)).getD 0
      let go (j stop : Nat) (pre : List (Place × Val)) : Option Made :=
        let l := (List.range lanes).flatMap (Ifma.chords L j)
        let d := reg ((Ifma.chordRounds.getD (j - 1) default).1)
        let own := ((if 0 < j ∧ j < 10 then [d] else []) ++ l.flatMap fun x => x.vars.filterMap fun | (.named s, _) => some (reg s) | _ => none).eraseDups
        make own ([15, 11, rcx, rbp, 8, if pre = [] then rax else rsp] ++ ((if j = 0 ∨ j = 2 then [] else [rbx]) ++ [rdi, rsi, rdx, 9, 10, 12, 13]).filter (!own.contains ·)) (.at stop) []
          (l.flatMap fun x => if x.kind = 0 then run d L step (8 * x.lane) else (regs x.kind).map (.reg <| Loc.v · x.lane)) (pre := pre) fun c => do
            pure (.wrap [] (← l.mapM fun x => do
              pure ⟨baseOf x.base, ← x.vars.flatMapM fun v => match v.1 with
                | .held kind k => held c (regs kind) k
                | .named s => ins c (reg s) L step (if (s == "W" || s == "C") && const S rbx == 0 then 0 else 8 * x.lane), L⟩))
      let (j, k) := (cuts.idxOf i, cuts.idxOf back)
      if start = 0 then none else if j < 5 then go j (if j < 4 then Ifma.fence p F lanes else last) []
      else if L = 8 && i == label s!"product{lanes}_free" && k < 5 then go (9 + k) back called else none
    let scratch (j : Nat) : Int := 8 * (scratchAt + j)
    -- avx2521 forms the factors of a round, and enters mul behind its copy of b
    let formed (unit : String) : Option Made :=
      let (loop, n) := (label (unit ++ "_loop"), (roundsOf unit).length)
      if i < loop || i > loop + 1500 then none else
      let calls := ((p.code.zipIdx.drop loop).takeWhile (·.1.mn != .s .ret)).filterMap fun x => if x.1.mn == .s .call then some x.2 else none
      let r := (loop :: calls.map (· + 1)).idxOf i
      if n ≤ r then none else
      let l := factors unit r
      let names := (roundsOf unit).flatMap (·.1.splitOn " ")
      let to (side lane : Nat) := if side = 0 then run 9 L step (8 * (4 * (n + r % 2) + lane)) else run 14 L 32 (scratch lane)
      make [9, 11, 12] [15, rax, rcx, rdx, rbx, rsi, rdi, rbp, 8, 10, 13] (.at (after p i fun x => x.mn == .s .lea && x.ops.head? == some (.r rsi 64))) []
        (l.flatMap (fun x => to x.2.1 x.2.2.1) ++ ((grid 2 4).filter fun y => !l.any fun x => (x.2.1, x.2.2.1) == y).flatMap fun y => to y.1 y.2) fun c => do
          pure (.most (← l.mapM fun x => do
            pure ⟨baseOf x.1, ← (x.2.2.2.map (·.2)).eraseDups.flatMapM fun s => match others.lookup s, s.toList with
              | some (q, a), _ => ins c q L step (8 * a)
              | _, ['(', k, j] => ins c 9 L step (8 * (4 * (n + k.toNat - 48) + j.toNat - 48))
              | _, _ => ins c 9 L step (8 * names.idxOf s), L⟩))
    let here (n : String) := avx2 && at' (F.name ++ n)
    if let some y := straight.find? fun y => y.start == i && (y.back == 0 || y.back == back) then
      let n := y.named F (const S rbx) fun r => match S.regs.get r with | some (.p b o) => some (b, o.toNat) | _ => none
      let fixed := ((Ifma.turns.find? (·.name == n)).map (·.fixed)).getD []
      let t := Ifma.turns.find? fun t => t.name == n && !t.outs.isEmpty
      let lanes := (grid 32 8).map fun x => Loc.v x.1 x.2
      some do
        let cut (outs : Option (List Watch)) := infer p {
                          entry := i, stop := .at y.stop, ins := if outs.isNone then [] else (t.map (·.ins.flatMap (·.2))).getD [], keepOnly := false, pre := (y.keep.filter (· == rbx)).map (.reg ·, .c (.ofNat 64 (const S rbx))) ++ (if y.back = 0 then [] else [(.reg rsp, .ptr nD 0), (.cell nD 0, .code back)]), preAt := fixed.map fun e => (e.1, .c (.ofNat 64 e.2))
                          outs := outs
                          like := some (hints nD S y.own ([rax, rcx, rbx, rdx, rsi, rdi, rbp, 8, 9, 10, 11, 12, 13, 15].filter (!(y.own ++ y.keep.erase rbx).contains ·) ++ lanes ++ flags ++ if y.want.isEmpty then [] else [Loc.k 7]) top (List.range 80)) }
        let all ← (cut none).mapError ("all: " ++ ·)
        let given := ((t.map (·.ins.flatMap (·.2))).getD []).filterMap fun | .mem r d => inputAt all.c r d | .reg l => (match all.c.pre.lookup (.reg l) with | some (.inp k) => some k | _ => none) | _ => none
        let clean := all.fn.body.foldl (fun (c : Array Bool) s => c.push (s.atoms.all fun | .n k => c.getD k false | _ => true)) ((List.range all.fn.nIn).map given.contains).toArray      -- made of the arguments alone
        let stored := all.c.post.filterMap fun | (.cell b k, .out j) => if (match all.fn.outs[j]? with | some (.n k) => !clean.getD k false | _ => true) then none else y.own.findSome? fun r => (match all.c.pre.lookup (.reg r) with | some (.ptr a o) => if a == b then some (Watch.mem r (8 * k - o.toInt : Int)) else none | _ => none) | _ => none
        let x ← t.elim (pure all) fun t => let l := t.outs.flatMap (·.2.2); cut (some (l ++ stored.filter fun | .mem r d => !l.any (fun | .mem s e => (r == s || y.own == [9, rdi]) && d == e | _ => false) | _ => false))      -- scratch words keep values
        let far (k : Nat) := if k < 2 ^ 20 then k else x.fn.nIn + (k - 2 ^ 20)
        pure [(x, [], t.elim .nothing fun t =>
          let (a, b) := ((t.ins.map (·.1)).zip (Ifma.behind 0 (t.ins.map (·.2.length))), (t.outs.map (·.1)).zip (Ifma.behind 0 (t.outs.map (·.2.1.length))))
          .chain (t.parts.map fun y => ⟨baseOf s!"link{y.1}", y.2.1.map far, y.2.2⟩) (t.outs.flatMap (·.2.1.map far)) (t.lanes.map fun l => (l.1.map (a.getD · default), l.2.map (b.getD · default))))]
    else if here "mul_four" && L = 8 then four [rsi, rdx] (put i) ten "mul" fun c j => do pure ((← ins c rsi L step (8 * j)) ++ (← ins c rdx L step (if const S rbx = 0 then 0 else 8 * j)))
    else if here "mul_vector" then four [rsi] (put i) ten "mul" fun c j => do pure ((← ins c rsi L step (8 * j)) ++ (← ins c 14 L 32 (scratch j)))
    else if here "sqr" && L = 9 then four [rsi] (put i) ten "sqr" fun c j => ins c rsi L step (8 * j)
    else if here "add_four" || here "sub_four" then
      four [rsi, rdx] (put i) ten (if here "add_four" then "plus" else "minus") fun c j => do pure ((← ins c rsi L step (8 * j)) ++ (← ins c rdx L step (8 * j)))
    else if here "scan_pass" then
      let size := const S 10
      make [] [rcx, 15, 11, rax, rdi, rsi] (.at (put i)) (run 9 (2 * L * size) ++ run rdx 1) ten (whole := [(9, 16 * L * size), (rdx, 32)]) (pre := [(.reg rcx, .c (.ofNat 64 (const S rcx)))]) fun c => do
        let t ← ins c 9 (2 * L * size)
        let h := const S rbx / (32 * L)
        let d ← ins c rdx 1
        pure (.look ((List.range (min 4 (const S rcx))).map fun j => ⟨L * j, d.head!, 16 * j, size, (grid (size / 4) (4 * L)).map fun x => t.getD ((2 * x.1 + h) * 4 * L + x.2) 0, if h = 0 then none else some [], 16⟩))
    else if at' (F.name ++ "sum4_block") 3 || at' (F.name ++ "sum8_block") then block (if const S rbx = 0 then "plus" else "minus") (if at' (F.name ++ "sum8_block") then 8 else 4) (stores i) true
    else if at' (F.name ++ "set") then set ()
    else if at' (F.name ++ "get") then
      cut "sum" (run rdi 9) (fun stop outs b => make [rdi, rsi] [] stop [] outs fun c => do pure (one b (← ins c rsi L step) 9)) (run rdi 9) "get"
    else if at' (F.name ++ "scan4_block") 3 || at' (F.name ++ "scan8_block") || at' (F.name ++ "scan_block") 3 then
      let n := if at' (F.name ++ "scan8_block") then 8 else min F.lanes (const S rcx)
      let size := const S 10
      let gap := offset S rsi - offset S rdi
      let near := gap == 8 || gap == 16      -- the start of a sum, or the two entries of a choice
      let odd := offset S rdx % 8      -- two digits at a time
      make (if near then [9] else [rdi, rsi, 9]) ([15, 11, rax, rbx, rcx] ++ if near then [rdi, rsi] else []) (whole := [(rdx, if odd = 0 then 16 else 24)]) (shift := odd)
        (pre := if near then [(.reg rdi, .ptr (nD + 1) 0), (.reg rsi, .ptr (nD + 1) (.ofNat 64 gap))] else []) (.at (after p i fun x => x.mn == .s .add && x.ops.head? == some (.r rdi 64))) (run 9 (2 * L * size) ++ run rdx (if odd = 0 then 1 else (n + 3) / 4 + 1) 8 (-odd))
        ((List.range n).flatMap fun (j : Nat) => run rdi L step (8 * j) ++ run rsi L step (8 * j)) fun c => do
          let t ← ins c 9 (2 * L * size)
          let half (h : Nat) := (grid (size / 8) (8 * L)).map fun x => t.getD ((2 * x.1 + h) * 8 * L + x.2) 0
          let d ← ins c rdx ((odd + 2 * n + 7) / 8) 8 (-odd)
          pure (.look ((List.range n).flatMap fun j => let k := odd + 2 * j; [⟨2 * L * j, d[k / 8]!, 8 * (k % 8), size, half 0, none, 16⟩, ⟨2 * L * j + L, d[k / 8]!, 8 * (k % 8), size, half 1, some F.scans.bias, 16⟩]))
    else if F.ifma then
      if false then none
      else if i == Ifma.raisesAt p F then piece 0 Ifma.raises 4 (label "twice_loop")
      else turn 0 <|> turn 1 <|> mul 4 <|> mul 8
    else if L = 9 then formed "twice" <|> formed "step" else round "twice" <|> round "step"

/-- The straight pieces, and the places at which rule is asked -/
def Field.places (F : Field) (p : Program) : List Ifma.Stretch × Std.HashSet Nat :=
  let straight := if F.ifma then Ifma.stretches p F else []
  let near := Std.HashSet.ofList (((p.labels.filter fun l => !(l.1.startsWith ("Lu_" ++ F.name ++ "_")) || l.1.endsWith "_end").flatMap fun l => [0, 3, 8, 11].map (l.2 + ·)) ++ [Ifma.raisesAt p F, Ifma.status p] ++ straight.map (·.start) ++
    p.code.zipIdx.filterMap fun x => if x.1.mn == .s .call && p.code[x.2 + 1]?.all (·.mn != .s .jmp) then some (x.2 + 1)
      else if x.1.mn == .v .vmovdqu && (match x.1.ops with | [.v 0 256, .mem a] => a.base == some rcx | _ => false) then some (x.2 - 1)
      else if x.1.mn == .s .cmp && x.1.ops.head? == some (.r rcx 64) then some x.2 else none)
  (straight, near)

def find (p : Program) (F : Field) (r : Run) (rs : List Ready) (known : Array (Job × List Nat × Judge × Use)) (parts := false) (places := F.places p) :=
  let g := call p F r
  let (straight, near) := places
  discover p (bases.length + rs.length) (g.job sysV p.data.length 0 []) (.inp g.nArg) (fun i S u => if near.contains i then rule p F g parts i S u straight else none) known (Done.start (bases.map fun _ => default) rs).uses
    (key := some fun S => [const S rcx, const S rdx, const S rbx, match S.mem.getCell p.data.length (offset S rsp / 8) with | some (.code j) => j | _ => 0])

def Field.test (F : Field) (p n : Nat) (tb : List (Option Fn)) (j : Judge) (t : Trie Fn) (f : Fn) : Option (List Lane × Fn) :=
  match F.halves, j with
  | true, .look l => if F.avx2 || l.all (·.bias.isNone) then splitTest F.limbs l f else none
  | _, .chain .. => if !F.ifma then none else (Judge.test F.width (F.baseLanes p n tb) F.scans j t f).map fun r =>      -- also for one argument of zeros
    let r := (r.1.map fun L => if L.ins.length ≤ 5 then L.regroup else L, r.2)      -- TWICE in eight lanes groups its products otherwise
    (r.1 ++ r.1.flatMap fun L => if L.name == "" then ((List.range L.ins.length).filter fun i => L.ins[i]?.any fun | .elem c pos => c < 200 && pos.length == F.limbs | _ => false).map L.zeroed else [], r.2)
  | _, _ => Judge.test F.width (F.baseLanes p n tb) F.scans j t f

def Field.fns (F : Field) (p n : Nat) (t : List (Option Fn)) : List Fn :=
  bases.zipIdx.map fun b => match b.1 with
    | "checkP" => checkRef (wordsOf p) | "checkN" => checkRef (wordsOf n) | "reduceP" => reduceRef (wordsOf p) | "reduceN" => reduceRef (wordsOf n)
    | "wmul" => thenFn 18 4 3 1
    | "get" => if F.lanes = 0 then (t.getD 7 none).getD default else thenFn F.limbs 6 2 (if F.name == "avx2521" then 1 else 3)
    | _ => (t.getD b.2 none).getD default

/-- The instructions INVERT, with the constants up to the moduli. -/
def invertWords (l : List Run) : List (List Nat × Nat) :=
  (l.flatMap fun r => ((decodeWords r.prog).filter (· % 256 == 7)).map ((r.consts.take 80).map (·.2), ·)).eraseDups
def pieces (D : Dump) (i : Nat) : List Run := (D.pieces i).map (writerRun D ·.1)
/-- All that the machine runs on secrets, or on public data, with these words PACE. -/
def allRuns (D : Dump) (paces : List Nat) (secret : Bool) : List Run := ((paces.map D.paced).flatMap fun E =>
  (List.range 19).map E.run ++ (([0, 1, 3].flatMap E.pieces).map (·.1)).eraseDups.map (writerRun E) ++ (List.range (E.form.size + 1)).map (digestRun E) ++ [wipeRun E]).filter (·.secret == secret)

/-- The runs in which units are sought: all for a value of each group below 16, and signing for four others. -/
def Field.sought (F : Field) (D : Dump) (secret : Bool) : List (List Run) :=
  ((F.paces.filter (·.headD 0 < 16)).map fun vs => allRuns D (vs.take 1) secret) ++ if secret && F.ifma then [16, 18, 144, 146].map fun v => [(D.paced v).run 2] else []

/-- From the load of PACE to the place where the code has been asked for -/
def askJob (p : Program) (F : Field) : Job × Nat :=
  let nD := p.data.length
  ({ entry := (call p F default).entry + 2, regions := [⟨nD, 952, 960, false⟩], aligns := [], pre := [(.reg rsi, .ptr nD 0), (.cell nD 119, .inp 0)], nArg := 1, pub := [0], outs := [], steps := 0, uses := [] },
    (p.labels.lookup ("Lu_" ++ F.name ++ "_asked")).getD 0)
/-- The part of END that clears d bytes of the stack, by whole cache lines -/
def sweepJob (p : Program) (F : Field) (d := margin) : Job × Nat :=
  let (nD, l) := (p.data.length, if F.name == "mulx384" then "Lu_leave128_stack" else if F.lanes = 2 then "Lu_leavenarrow_stack" else "Lu_leave512_stack")
  let loop := (p.labels.lookup l).getD 0
  ({ entry := loop - (if F.name == "mulx384" || F.lanes = 2 then 7 else 5), regions := [⟨nD, 0, d, true⟩], aligns := [(nD, 64, 0)], nArg := 0, pub := [], outs := [], steps := 0, uses := []
     pre := [(.reg rsp, .ptr nD (.ofNat 64 d)), (.reg 14, .ptr nD (.ofNat 64 d)), (.reg rcx, .c 63), (.reg 15, .c (.ofNat 64 ((d - margin) / 256)))] ++ (List.range 4).map fun k => (.reg (Loc.v 0 k), .c 0) },
    after p loop fun x => x.mn == .s .mov && x.ops.head? == some (.r rsp 64))
/-- The contracts of the units that are proved by cases: this, and the question for the code -/
def askFound (p : Program) (F : Field) : List Contract :=
  { Inv.common p (sweepJob p F).1 [[]] (sweepJob p F).2 with aligns := [(p.data.length, 16, 0)] } :: if F.ifma then [] else [Inv.common p (askJob p F).1 [[true], [false]] (askJob p F).2]
def askOk (p : Program) (F : Field) (c : Contract) : Bool := if c.pub.isEmpty then Inv.lined p p.data.length (sweepJob p F).1 (sweepJob p F).2 c else Inv.skips p 4 (askJob p F).1 (askJob p F).2 c
def askReady (c : Contract) : Ready := ⟨c, c.pub.length, 0, []⟩

abbrev Units := List (Job × List Nat × Judge)

/-- The units that the lists of runs need (a search): those of the first list, then side by side what the others add. -/
def findUnits (p : Program) (F : Field) (rs : List Ready) (l : List (List Run)) : Units :=
  let places := F.places p
  let go (known) (l : List Run) := match l.foldlM (fun known r => (·.2) <$> find p F r rs known false places) known with | .ok known => known | .error e => panic! e
  let first := go #[] (l.headD [])
  let more := (l.tail.map fun x => Task.spawn fun _ => (go first x).toList.drop first.size).flatMap Task.get
  let (full, rest) := (first.toList ++ more).partition fun u => !F.ifma && match u.2.2.1 with | .look l => l.length == 4 | _ => false
  let full : List (Job × List Nat × Judge × Use) := full.map fun u => ({ u.1 with pre := u.1.pre.filter fun e : Place × Val => e.1 != .reg (if F.avx2 then rcx else rbp) }, u.2)      -- one for all counts from four on, after those for fewer
  ((rest ++ full).eraseDupsBy (·.1 == ·.1)).map fun u => (u.1, u.2.1, u.2.2.1)

def unitsOf (p : Program) (F : Field) (q n : Nat) (t : List (Option Fn)) (rs : List Ready) (l : Units) : Option Done := (Done.start (F.fns q n t) rs).units (F.test q n t) p l

/-- The steps of the whole call (a search). -/
def stepsIn (p : Program) (d : Done) (g : Call) : Nat := (stepsUntil p (g.job sysV p.data.length 0 d.uses.reverse) (.inp g.nArg)).getD 0

/-- q holds of the whole call. -/
def wholly (p : Program) (d : Done) (g : Call) (q : Contract × Fn → Bool) : Bool := foundOk (fun _ => stepsIn p d g) fun n => (d.whole p sysV g n).any q

/-- The function of the whole call (a search). -/
def fnOf (p : Program) (d : Done) (g : Call) : Fn := ((d.whole p sysV g (stepsIn p d g)).map (·.2)).getD default

/-- The values that have to be tried -/
def Field.tried (F : Field) (vs : List Nat) : List Nat := if F.ifma then vs else [0]

/-- The call of program i computes f. -/
def runOk (p : Program) (F : Field) (d : Done) (D : Dump) (i : Nat) (f : Fn) : Bool :=
  let g := call p F (D.run i)
  if (D.run i).secret then
    foundOk (fun _ => (d.reach p sysV g ((p.labels.lookup "Lu_store").getD 0), stepsIn p d g)) fun n => (d.over p sysV g n.1 n.2).any fun r =>
      r.2 = f && (g.wipes sysV p.data.length (depth g.toRun) r.1 && zeroed (scratch sysV F.ifma) r.1)
  else wholly p d g (·.2 = f)

def caseOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => fnOf p d (call p F ((D.paced (x.1.headD 0)).run x.2))) fun f =>
    D.judged x.2 le d.means f (F.lanes == 0) && (F.tried x.1).all fun v => runOk p F d (D.paced v) x.2 f

def carry (F : Field) (D : Dump) : List Arg := (List.range 4).map (fun k => Arg.data 0 (number9 (slot k))) ++ (List.range 2).flatMap fun c =>
  (List.range (if F.lanes = 0 then (memoryWords - fieldAt) / D.form.unit else 600)).map fun e => inState D (.elem c (D.form.element e))

def writerSteps (d : Done) (D : Dump) (i : Nat) (l : List (List Nat × Fn)) : List Step := (D.pieces i).map fun x => ⟨(l.lookup x.1).getD default, d.means, x.2.map (inState D)⟩

def readsDigest (le : Nat → Nat → Bool) (d : Done) (n : Nat) (f : Fn) : Bool :=
  netCheck le d.means rawBase (Dump.bytesGiven 0 0 n) f [.data 0 [0], .data 0 (number9 1)] noNeed (digestTree n)

/-- The test of bit 2 of input k, with nodes from n on -/
def asked (k n : Nat) (b : Bool) : List Stmt :=
  [.cat [⟨.c 0, 0, 2⟩, ⟨.n k, 2, 1⟩], .op .eqz (.n n) (.c 0) (.c 0)] ++ if b then [.op .eqz (.n (n + 1)) (.c 0) (.c 0), .assert (.n (n + 2))] else [.assert (.n (n + 1))]

/-- The run that reads a digest, if bit 2 of PACE is b: the unit for both cases forgets what r10 holds. -/
def quietOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (n : Nat) (b : Bool) : Bool :=
  let (g, nD) := (call p F (digestRun D n), p.data.length)
  let j := { g.job sysV nD 0 (d.uses.filter (·.c.entry != g.entry + 2)) with path := [!b] }
  foundOk (fun _ => (stepsUntil p j (.inp g.nArg)).getD 0) fun steps => (check p { j with steps }).any fun r =>
    let a := asked (g.atControl + 120) r.2.nIn b
    r.2.body.take a.length == a && d.calls { r.2 with body := r.2.body.drop a.length } && wfBody r.2.nIn r.2.body && g.atControl + 120 < r.2.nIn &&
      g.opens sysV nD r.1 && g.returns sysV nD r.1 && g.tidy sysV nD r.1 && g.unwritten nD r.1 && readsDigest le d n r.2

/-- The run that reads a digest of x.2 bytes. -/
def digestOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  (F.ifma || [false, true].all (quietOk p F le d (D.paced 0) x.2)) && foundOk (fun _ => fnOf p d (call p F (digestRun D x.2))) fun f =>
    readsDigest le d x.2 f && (F.tried x.1).all fun v =>
      let g := call p F (digestRun (D.paced v) x.2)
      wholly p d g fun r => r.2 = f && (!F.ifma || g.tidy sysV p.data.length r.1) && g.unwritten p.data.length r.1

def wipeOk (p : Program) (F : Field) (d : Done) (D : Dump) (v : Nat) : Bool :=
  let g := call p F (wipeRun (D.paced v))
  wholly p d g fun r => g.wipes sysV p.data.length margin r.1

end NistP.Small.X86
