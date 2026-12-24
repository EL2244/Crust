import NistP.Small.Check.Judge
import NistP.Small.Check.Lag
import NistP.Small.Check.A64Loops
import NistP.Small.Check.A64Turns
import Isa.A64.Sem
/-! # Where the units of machine_aarch64.S are cut (a search; part of the statements: aapcs, deep and unasked only) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

abbrev Made := Except String (List (Found × List Nat × Judge))
def need {α : Type} (what : String) (o : Option α) : Except String α := match o with | some x => pure x | none => throw s!"no {what}"
def run (r : Loc) (n : Nat) (step : Nat := 8) (first : Int := 0) : List Watch := (List.range n).map fun (k : Nat) => .mem r (first + step * k)
def ins (c : Contract) (r : Loc) (n : Nat) (step : Nat := 8) (first : Int := 0) : Except String (List Nat) :=
  (List.range n).mapM fun (k : Nat) => need s!"input {r} {first + step * k}" (inputAt c r (first + step * k))
def const (S : St) (r : Loc) : Nat := match S.regs.get r with | some (.c v) => v.toNat | _ => 0
def offset (S : St) (r : Loc) : Nat := match S.regs.get r with | some (.p _ v) => v.toNat | _ => 0

/-- The procedure call standard, for a caller whose PSTATE.DIT is dit. -/
def aapcs (dit : W) : Abi :=
  ⟨(List.range 6).map xLoc, spLoc, some (xLoc 30), xLoc 0, (List.range 11).map (fun i => xLoc (19 + i)) ++ (List.range 8).map (fun i => Loc.v (8 + i) 0), none, [(ditLoc, dit)]⟩

/-- Cut out of the code on numbers, and written in terms of these; then the same for the field. -/
def cut : List String := ["checkP", "checkN", "add", "reduceP", "reduceN", "front", "status",
  "open", "first", "step0", "step1", "step2", "step3", "step4", "step5", "next", "close", "startP", "startN", "updateP", "updateN", "lastP", "lastN", "sign", "leave", "sixty", "splitP", "splitN"]
def tied : List String := ["wmul", "steps", "halves", "passP", "passN", "passesP", "passesN", "stored", "loadedP", "loadedN", "enterP", "enterN", "laidP", "laidN", "takenP", "takenN", "firstP", "firstN", "endP", "endN",
  "tailP", "tailN", "invertP", "invertN", "high", "test", "overP", "overN"]
def cutField : List String := ["set", "mul", "sqr", "plus", "minus", "neg", "join", "mulw", "sqrw", "wide", "narrow", "part0", "part1", "part2", "part3", "part4", "part5", "part6", "part7", "double", "openPlus", "openMinus", "mull", "sqrl", "mulq", "mult"] ++ (List.range links521.length).map (s!"chain{·}")
def linkNames : List String := (List.range 120).map (s!"link{·}")
def bases : List String := cut ++ tied ++ cutField ++ ["get", "twice"] ++ linkNames
def baseOf (s : String) : Nat := bases.idxOf s

structure Field where
  name : String
  limbs : Nat       -- of an element
  words : Nat       -- of a number below n
  sixty : Nat       -- limbs of INVERT
  passes : Nat
  p : Nat
  n : Nat
  deriving Inhabited

def app (f : String) (args : List Atom) (k : Nat) : Stmt := .app (baseOf f) args k

open Inv in
def ties (passes : Nat) : List Fn :=
  let both (f : String → Fn) := [f "P", f "N"]
  let b := baseOf
  let veiled := Lag.veiled (b "halves")
  [⟨18, [app "front" (nodes 0 18) 9, app "reduceN" (nodes 18 9) 9], nodes 27 9⟩,
   Lag.stepsFn (b "first") (b "step0"), Lag.halvesFn] ++
  both (fun m => Lag.passFn (b "open") (b "steps") (b ("update" ++ m)) (b "next") (b "close")) ++ both (fun m => repeatFn (b ("pass" ++ m)) 43 (Lag.groups passes)) ++
  [veiled (b "sixty") 9 9 (Lag.inputs 9 fun _ => false) fun _ => true] ++ both (fun m => veiled (b ("split" ++ m)) 9 36 (Lag.inputs 9 fun _ => true) fun _ => false) ++
  both (fun m => Lag.afterFn (b ("loaded" ++ m)) (b "stored") 9 36) ++
  both (fun m => veiled (b ("enter" ++ m)) 9 36 (Lag.inputs 9 fun _ => false) fun _ => true) ++ both (fun m => veiled (b ("laid" ++ m)) 9 36 (Lag.inputs 9 fun _ => false) fun _ => true) ++
  both (fun m => Lag.startFn (b ("taken" ++ m))) ++ both (fun m => ⟨37, [app ("last" ++ m) (nodes 0 37) 38], nodes 37 36⟩) ++
  both (fun m => Lag.tailFn (b "sign") (b ("last" ++ m)) (b "leave") (b ("reduce" ++ m))) ++
  both (fun m => Lag.inverseFn (b ("first" ++ m)) (b ("passes" ++ m)) (b ("tail" ++ m))) ++ [⟨9, [], []⟩, Lag.testFn] ++
  both (fun m => ⟨43, [app ("pass" ++ m) (nodes 0 43) 43, app ("tail" ++ m) (nodes 43 43) 9], nodes 86 9⟩)

/-- The operands of the eight multiplications of a turn of TWICE: 0 to 3 is the state, 4 to 11 are the products, of which the last four are the new state.
SVE2: σ, η, t, H; w², e², G, t².  NEON: σ, η, t, w; e², t², G, F. -/
def Field.parts (F : Field) : List (List Nat) :=
  if F.name != "521" then [[3, 0], [3, 0, 2], [3, 0, 2], [2], [6, 5], [6, 4, 1], [6, 4], [6, 4, 7]] else [[3, 2], [2], [0, 3, 2], [0, 3, 2], [6, 4], [7, 1], [7], [7, 5, 6, 4]]

open Inv in
def chained (L : Nat) (parts : List (List Nat)) : Fn :=
  ⟨4 * L, parts.zipIdx.map fun s => .app (baseOf "part0" + s.2) (s.1.flatMap fun e => nodes (L * e) L) L, nodes (8 * L) (4 * L)⟩

open Inv in
def joined (L : Nat) : Fn := ⟨L, [app "join" (nodes 0 L) 9, app "reduceP" (nodes L 9) 9], nodes (L + 9) 9⟩

def Field.table (F : Field) (numbers field : List (Option Fn)) (links : List (Option Fn) := []) : List Fn := (numbers.map (·.getD default) ++ ties F.passes) ++ (field.map (·.getD default) ++
  [joined F.limbs, chained F.limbs F.parts] ++ (List.range linkNames.length).map fun k => (links.getD k none).getD default)

/-- Loops whose turns are straight (A64/turns.py), with the registers that point to elements -/
def straight : List (String × List Nat) := [("twice384s", []), ("twice521s", []), ("twice384", []), ("twice384p", []), ("step384s", [0, 1]), ("step521s", [0, 1]), ("step384", [0, 1]), ("step384s_last", [0]), ("step521s_last", [0])]

/-- The end of STEP stores at d, which may lie a word below the rooms. -/
def moved (n : String) (pre : List (Place × Val)) : String := if n.endsWith "_last" && pre.any (fun | (.cell .., .ptr _ o) => o == -8 | _ => false) then "8" else ""

def xs (a n : Nat) : List Loc := (((List.range' a 31).filter (· != 18)).take n).map xLoc
def lanes (r n : Nat) : List Loc := (List.range n).map fun i => Loc.v (r + i / 2) (i % 2)
def regs (l : List Loc) : List Watch := l.map .reg
def inRegs (c : Contract) (l : List Loc) : Except String (List Nat) := l.mapM fun r => need s!"input {r}" (inputIn c r)

/-- From the first REPEAT on -/
def looped : List Nat → List Nat
  | w :: v :: r => if w % 256 == 19 then w :: v :: r else if [18, 23, 24].contains (w % 256) then looped r else looped (v :: r)
  | _ => []
/-- In ECDH by a method: the doubling that a window repeats, and the rest of the window -/
def segments (prog : List Nat) : List (List Nat) :=
  if !prog.any (fun w => w % 65536 == 264 && w / 2 ^ 32 % 65536 % 10 != 0) then [] else
  let body := ((looped prog).drop 1).takeWhile (· % 256 != 20)
  let moving (w : Nat) := w % 256 == 17 && w / 2 ^ 48 != 0
  let head := body.takeWhile (!moving ·)
  let period := ((List.range' 1 head.length).find? fun k => head.length % k == 0 && head.drop k == head.take (head.length - k)).getD 0
  [head.take period, (body.drop head.length).dropWhile moving].filter (· != [])

def rule (p : Program) (F : Field) (g : Call) (first : Nat) (i : Nat) (S : St) (known : List Use) : Option Made :=
  let nD := p.data.length
  let label (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let at' (n : String) (d : Nat := 0) := (p.labels.lookup ("Lm_" ++ n)).any (· + d == i)
  let top := (List.range 96).map (g.stack / 8 - ·)
  let x := xLoc
  let ok : Int := match (p.code.getD (label "END") default).mn with | .a (.ld _ _ _ _ (.off _ k)) => k | _ => 0
  let flags := [Loc.cf, Loc.zf, Loc.sf, Loc.of]
  let asked := (top.filter fun k => (S.mem.getCell nD k).any fun | .code _ | .cp .. => k + 21 < g.stack / 8 | _ => false).zipIdx.map fun e => (Place.cell nD e.1, Val.ptr (nD + 30 + e.2) 0)      -- code that is asked for
  let like (own drop : List Loc) := let h := hints nD S own (drop ++ flags) top (List.range 80); { h with pre := h.pre ++ asked, aligns := [(nD, 16, 0), (nD + 2, 64, 0)] }
  let to (n : String) : Stop := .at (label n)
  let make (own drop : List Loc) (stop : String) (must outs : List Watch) (j : Contract → Except String Judge) (pre : List (Place × Val) := []) (whole : List (Loc × Nat) := []) : Option Made := some do
    let y ← infer p { entry := i, stop := to stop, ins := must, outs := some outs, like := some (like own (drop ++ whole.map (·.1))), keepOnly := false
                      pre := pre ++ whole.zipIdx.map (fun e => (.reg e.1.1, .ptr (nD + e.2) 0)), regions := whole.zipIdx.map fun e => ⟨nD + e.2, 0, e.1.2, false⟩ }
    pure [(y, [], ← j y.c)]
  let one (b : String) (a : List Nat) (w : Nat) (keep : List String := []) : Judge := .wrap (keep.map baseOf) [⟨baseOf b, a, w⟩]
  let w := const S (x 4)
  let m := if offset S (x 2) == 0 then "P" else "N"
  let L := F.limbs
  let f := F.name
  let again := (S.mem.getCell nD (offset S spLoc / 8 + 54)).any fun | .c v => (looped g.prog).head?.any (v.toNat + 1 < · / 256 % 256) | _ => false      -- the units inside are known
  let ahead (l : List Nat) := l.zipIdx.all fun e => g.prog[offset S (x 27) / 8 + e.2]? == some e.1
  if let some l := (if at' ("next" ++ f) && again then (segments g.prog).find? ahead else none) then some do      -- run once, and put in where it is called
    let sp := offset S spLoc / 8
    let top := if f == "521" then 56 else 55      -- as in findBody
    let frame := [sp + 47, sp + 55].take (top - 54) |>.filterMap fun k => (S.mem.getCell nD k).bind fun
      | .c v => some (Place.cell nD k, Val.c v) | .p b o => some (.cell nD k, .ptr b o) | .code j => some (.cell nD k, .code j) | _ => none
    let cells (w : Nat) := [16, 32, 48].flatMap fun s => List.range' (w / 2 ^ s % 65536) (w / 256 % 256 * (if L == 9 then 9 else if f == "384w" then 6 else 8))
    let fixed := (List.range 80 ++ l.flatMap cells).eraseDups.filterMap fun k => if k < 80 ∨ fieldAt ≤ k ∧ k < fieldAt + 18 then (S.mem.getCell (nD + 2) k).bind fun | .c v => some (Place.cell (nD + 2) k, Val.c v) | _ => none else none
    let unit := if L == 9 then 9 else if f == "384w" then 6 else 8
    let room := (l.flatMap cells).filter (fieldAt + 2 * unit ≤ ·)
    let attempt (n : Nat) := infer p {
                      regions := [⟨nD, 8 * sp, 8 * sp + 368, true⟩, ⟨nD, 8 * sp + 376, 8 * (sp + top), false⟩, ⟨nD + 2, 0, 640, false⟩, ⟨nD + 2, 8 * scratchAt, 8 * fieldAt, true⟩, ⟨nD + 2, 8 * fieldAt, 8 * (fieldAt + 2 * unit), false⟩,
                        ⟨nD + 2, 8 * room.foldl min memoryWords, 8 * (room.foldl max 0 + 1), true⟩, ⟨nD + 50, 0, 8 * l.length, false⟩]
                      entry := i, stop := .at i n, aligns := [(nD, 16, 0), (nD + 2, 64, 0)], uses := known, ins := [.cell nD (sp + 54), .cell (nD + 2) (scratchAt + 47)]
                      pre := [(.reg spLoc, .ptr nD (.ofNat 64 (8 * sp))), (.reg (x 28), .ptr (nD + 2) 0), (.reg (x 27), .ptr (nD + 50) 0)] ++ frame ++ fixed ++ (if f.endsWith "s" then [(.reg (Loc.v 0 4), .c 0x101)] else []) ++ l.zipIdx.map (fun e => (.cell (nD + 50) e.2, .c (.ofNat 64 e.1)))
                      only := some (((scratchAt + 47) :: l.flatMap fun w => (cells w).take (w / 256 % 256 * 9)).eraseDups.map (.cell (nD + 2))) }
    let y ← ((List.range (l.length / 2)).findSome? fun k => (attempt (l.length - k)).toOption.filter (·.c.post.lookup (.reg (x 27)) == some (.ptr (nD + 50) (.ofNat 64 (8 * l.length))))).elim (attempt l.length) pure      -- some instructions are taken in twos
    pure [(y, known.map (·.f), .nothing)]
  else if let some (n, own) := straight.find? (at' ·.1) then some do
    let frame := top.filterMap fun k => (S.mem.getCell nD k).bind fun | .c v => some (Place.cell nD k, Val.c v) | .p b o => if S.regs.get (x 0) == some (.p b ((o + 15) &&& -16)) then some (.cell nD k, .ptr (nD + 7) (o - offset S (x 0))) else none | _ => none
    let t := turns.find? fun t => t.name == n ++ moved n frame ++ "@" ++ f
    let distance := match S.mem.getCell nD (offset S spLoc / 8 + if f == "384" then 32 else 21) with | some (.c v) => v.toInt | _ => 0
    let apart : Watch → Watch := fun | .mem r d => .mem r (if d < 2 ^ 39 then d else d - 2 ^ 40 + distance) | w => w
    let l := like (own.map x) (((List.range 27).filter (!own.contains ·)).map x ++ x 30 :: (List.range 32).flatMap fun r => [Loc.v r 0, Loc.v r 1])
    let y ← infer p { entry := i, stop := to (n ++ "_end"), ins := ((t.map (·.ins.flatMap (·.2))).getD []).map apart, outs := t.map (·.outs.flatMap (·.2.2)), like := some { l with pre := l.pre ++ frame }, keepOnly := false, gap := 4 }
    let far (k : Nat) := if k < 2 ^ 20 then k else y.fn.nIn + (k - 2 ^ 20)
    pure [(y, [], t.elim .nothing fun t => X86.Ifma.oneLane ((t.ins.map (·.1)).zip (X86.Ifma.behind 0 (t.ins.map (·.2.length)))) (t.parts.map fun y => ⟨baseOf s!"link{y.1}", y.2.1.map far, y.2.2⟩) (t.outs.map fun y => (y.1, y.2.1.map far)))]
  else if at' "CHECK" then make [x 1] [] "check_st" (.mem spLoc ok :: run (x 1) 9) [.reg (x 0)] fun c => do pure (one ("check" ++ m) ((← ins c spLoc 1 8 ok) ++ (← ins c (x 1) 9)) 1)
  else if at' "reverse" && const S (x 6) != 0 then some do
    let n := const S (x 3)
    let y ← infer p { entry := i, stop := to "next", ins := run (x 1) (cellsOf n), outs := some (run (x 0) 9), like := some (like [] [x 0, x 1]), keepOnly := false
                      pre := ([(.reg (x 0), .ptr nD 0), (.reg (x 1), .ptr (nD + 1) 0)].take (min 2 (n + 1))) ++ (List.range 9).map (.cell nD ·, .c 0)
                      regions := [⟨nD, 0, 72, true⟩, ⟨nD + 1, 0, n, false⟩].take (min 2 (n + 1)) }
    pure [(y, [], .load ((List.range n).map fun j => (j / 8, 8 * (j % 8))))]
  else if at' "reverse" then
    make [x 0] [] "next" (.reg (x 6) :: run (x 1) 9) (run (x 0) (cellsOf (const S (x 3)))) (whole := [(x 1, 72)]) fun c => do
      pure (.store (← need "ok" (inputIn c (x 6))) (← ins c (x 1) 9) (const S (x 3)) (packing 8 (const S (x 3))))
  else if at' "WADD" then make [x 1, x 2] [x 0] "WADD_st" (run (x 1) 9 ++ run (x 2) 9) (regs (xs 5 9)) fun c => do pure (one "add" ((← ins c (x 1) 9) ++ (← ins c (x 2) 9)) 9)
  else if at' "reduce" then make [] [x 0] "reduce_st" (regs (xs 5 9)) (regs (xs 15 9)) fun c => do pure (one ("reduce" ++ m) (← inRegs c (xs 5 9)) 9)
  else if at' "WMUL" then
    make [x 0] [] "reduce_st" (run (x 0) 9 ++ run (x 1) 9) (regs (xs 15 9)) (whole := [(x 1, 72)]) fun c => do pure (one "wmul" ((← ins c (x 0) 9) ++ (← ins c (x 1) 9)) 9)
  else if at' "DIGITS_four" && const S (x 3) < 4 then some do      -- digits that begin inside a word, or one column inside a slot: up to the store
    let n := const S (x 3)
    let k := if n = 1 then w / 2 ^ 56 / 64 + 1 else 9
    let y ← infer p { entry := i, stop := .at (i + 22), ins := run (x 1) (max k ((w / 2 ^ 56 / 8 + 3) / 8 + 1)), outs := some [.reg (x 13)], like := some (like [] [x 0, x 1, x 11, x 16]), keepOnly := false
                      pre := [(.reg (x 1), .ptr nD 0)], regions := [⟨nD, 0, 8 * k + 8, false⟩] }
    pure [(y, [], .digits (List.range k) n (w / 2 ^ 48 % 256) (w / 2 ^ 56) (packing 4 n) (some true))]
  else if at' "DIGITS" 3 && (const S (x 3) != 1 || offset S (x 1) == 8 * slot 10) then
    let n := const S (x 3)
    make [x 0] [] "next" (run (x 1) 9 ++ run (x 0) (n / 4 + 1 + min 1 (n % 4))) (run (x 0) (n / 4 + 1 + min 1 (n % 4))) (whole := [(x 1, 80)]) fun c => do pure (.digits (← ins c (x 1) 9) n (w / 2 ^ 48 % 256) (w / 2 ^ 56) (packing 4 n) (some true))
  else if at' "status_end" 1 then make [] [x 0] "return" [] [] fun _ => pure .nothing      -- all is cleared
  else if at' "status" then make [] [] "status_end" [.reg (x 0)] [.reg (x 0)] fun _ => pure (one "status" [0] 1)
  else if at' "INVERT_limbs" then some do
    let first := first + known.length
    let limbs := regs (lanes 8 36)
    let a ← infer p { entry := i, stop := to "INVERT_asks", ins := run (x 1) 9, outs := some limbs, like := some (like [] [x 0]), keepOnly := false }
    let only (l : List Loc) : Contract := { a.c with pre := [], post := a.c.post.filter fun e => match e.1 with | .reg r => l.contains r | _ => true }
    let pre := [(Place.reg (x 24), Val.ptr (nD + 20) 0), (.reg (x 3), .c (.ofNat 64 (const S (x 24)))), (.reg (x 4), .c (.ofNat 64 w))]      -- code that is asked for, and the step
    let b ← infer p {
      entry := label "INVERT_group", stop := to "INVERT_count", ins := limbs ++ regs (xs 5 4 ++ [x 26, x 13, x 14]), outs := some (limbs ++ regs (xs 5 4 ++ [x 26, x 13, x 14]))
      like := some (only [x 20, Loc.v 29 0, Loc.v 30 0]), keepOnly := false, pre }
    let c ← infer p { entry := label "INVERT_group", stop := to "INVERT_count", ins := .reg (x 5) :: limbs ++ regs [x 26, x 13, x 14], outs := some limbs, like := some (only [x 20, Loc.v 30 0])
                      keepOnly := false, pre := pre ++ (.reg (Loc.v 29 0), .c 0x2000000020000000) :: (xs 6 3).map (.reg ·, .c 0) }
    let d ← infer p { entry := label "INVERT_last", stop := to "INVERT_signed", ins := limbs.take 1, outs := some [.reg (x 5)] }
    let e ← infer p { entry := label "INVERT_words", stop := to "INVERT_reduce", ins := limbs, outs := some (regs (xs 5 9)) }
    let r ← infer p { entry := label "reduce", stop := to "reduce_st", ins := regs (xs 5 9), outs := some (regs (xs 15 9)), like := some (like [] [x 0]), keepOnly := false }
    let parts := [(b, one ("pass" ++ m) (List.range 43) 43), (c, one ("end" ++ m) (List.range 37) 36), (d, one "sign" [0] 1), (e, one "leave" (List.range 36) 9), (r, one ("reduce" ++ m) (List.range 9) 9)]
    let (old, new) := parts.partition fun y => known.any (·.c == y.1.c)
    let all := known.filter (fun u => old.any (·.1.c == u.c)) ++ new.zipIdx.map fun y => ⟨first + y.2, y.1.1.c, y.1.1.fn.nIn, y.1.1.fn.outs.length⟩
    let y ← infer p { entry := i, stop := to "reduce_st", ins := run (x 1) 9, outs := some (regs (xs 15 9)), like := some (like [] [x 0]), keepOnly := false, uses := all
                      preAt := [(.mem spLoc 448, .ptr (nD + 20) 0)] }
    pure (new.map (fun y => (y.1, [], y.2)) ++
      [(y, all.map (·.f), one ("invert" ++ m) (List.range 9) 9 (["open", "first", "next", "close", "update" ++ m, "last" ++ m, "leave", "reduce" ++ m] ++ (List.range 6).map (s!"step{·}")))])
  else if g.secret && at' ("SET" ++ f) && w % 256 == 9 && offset S (x 1) == 8 * slot 11 then some do      -- zero, which clears the field, stays a constant
    let l := like [x 0] [x 1]
    let frame := top.filterMap fun k => (S.mem.getCell nD k).bind fun | .c v => some (Place.cell nD k, Val.c v) | _ => none
    let y ← infer p { entry := i, stop := to (if L = 9 then s!"carry{f}_st" else s!"next{f}"), outs := some [], like := some { l with pre := l.pre ++ frame }, keepOnly := false
                      regions := [⟨nD, 0, 72, false⟩], pre := (.reg (x 1), .ptr nD 0) :: (List.range 9).map (.cell nD ·, .c 0) }
    pure [(y, [], .nothing)]
  else if at' ("scan" ++ f) 7 then      -- behind the step of the pointer x9 to code, which is 0 or 256
    let size := 8 * const S (x 26)
    let n := min 4 (const S (x 3))
    make [x 6] [x 3, x 7, x 30, x 9, x 10] s!"scan{f}_st" (whole := [(x 2, 8)]) (run (x 6) (L * size) ++ run (x 2) 1) (regs ((grid 4 L).map fun e => Loc.v (2 * e.2 + e.1 / 2) (e.1 % 2))) (pre := [(.reg (x 3), .c (.ofNat 64 (const S (x 3)))), (.reg (x 9), .ptr (nD + 40) 0), (.reg (x 10), .ptr (nD + 41) 0)]) fun c => do
      let t ← ins c (x 6) (L * size)
      let d ← ins c (x 2) 1      -- a word as DIGITS wrote it, at any place
      pure (.look ((List.range n).map fun j => ⟨L * j, d.head!, 16 * j, size, t, none, 15⟩))
  else if at' s!"scan{f}_negate" then
    make [x 1] [] s!"scan{f}_negate_st" (run (x 1) L ++ run (x 2) 1) (regs (if L = 6 then xs 8 6 else lanes 0 L)) (whole := [(x 2, 2)])
      fun _ => pure (.sign L 0 (List.range L) (baseOf "neg") (if L = 6 then 0 else 1) 15)
  else if f == "384w" then      -- routines on elements at x1 and x2 and in registers, with the result in x4 to x9
    let routine (stop b : String) (at' l : List Loc) (i := i) : Option Made := some do
      let y ← infer p { entry := i, stop := to stop, ins := at'.flatMap (run · 6) ++ regs l, outs := some (regs (xs 4 6)) }
      pure [(y, [], one b (List.range (6 * at'.length + l.length)) 6)]
    let stored (b : String) (l : List Loc) : Option Made := some do      -- the result may replace a factor
      let base (r : Loc) := nD + if S.regs.get r == S.regs.get (x 0) then 0 else 1 + l.idxOf r
      let cells (r : Loc) := (List.range 6).map (Watch.cell (base r))
      let y ← infer p { entry := i, stop := to "reduce384w_end", pre := (x 0 :: l).map fun r => (.reg r, .ptr (base r) 0), ins := ((l.map base).eraseDups.flatMap fun b => (List.range 6).map (.cell b)), outs := some (cells (x 0)) }
      pure [(y, [], one b (l.flatMap fun r => List.range' (6 * (l.map base).eraseDups.idxOf (base r)) 6) 6)]
    if at' "single384w" then stored "mul" [x 1, x 2]
    else if at' "square384w" then stored "sqr" [x 1]
    else if at' "step384w_double" then make [x 0] [x 30] "step384w_doubled" (regs (xs 4 6)) (regs (xs 4 6)) fun _ => pure (one "double" (List.range 6) 6)
    else if at' "plus384w" then routine "plus384w_end" "plus" [] (xs 4 12)
    else if at' "minus384w" then routine "minus384w_end" "minus" [] (xs 4 12)
    else if at' "products384w" 3 || at' "squares384w" 2 then some do      -- d, a and b of four products lie in the frame; a factor shares the base of a result that it is
      let square := at' "squares384w" 2
      let place (k : Nat) := S.mem.getCell nD (offset S spLoc / 8 + 20 + k)
      let ds := ([0, 3, 6, 9].map place).eraseDups
      let base (k : Nat) := if ds.contains (place k) then nD + 2 + ds.idxOf (place k) else nD + 6 + k
      let element (k : Nat) := (List.range 6).map (base k, ·)
      let factors (k : Nat) := element (k + 1) ++ if square then [] else element (k + 2)
      let last := [0, 3, 6, 9].filter fun k => [3, 6, 9].all fun j => j ≤ k || place j != place k
      let ins := ([0, 3, 6, 9].flatMap factors).eraseDups
      let y ← infer p { entry := i, stop := to (if square then "squares384w_back" else "products384w_back"), aligns := [(nD, 16, 0)], gap := 4
                        pre := [(.reg spLoc, .ptr nD 0), (.reg (x 28), .ptr (nD + 1) 0)] ++ (((List.range 12).filter fun k => !square || k % 3 != 2).map fun k => (.cell nD (20 + k), .ptr (base k) 0))
                        ins := ins.map fun e => .cell e.1 e.2, outs := some ((last.flatMap element).map fun e => .cell e.1 e.2) }
      let job := { y.job with regions := y.job.regions.map fun r => { r with lo := r.lo / 8 * 8, hi := if r.base == nD + 1 then (r.hi + 7) / 8 * 8 else r.hi } }
      let (c, fn) ← need "words" (check p job)
      pure [({ y with job, c, fn }, [], .most (last.map fun k => ⟨baseOf ((if square then "sqr" else "mul") ++ if k < 6 then "w" else ""), (factors k).map ins.idxOf, 6⟩))]
    else if at' "twice384w_cut" then make [x 1, x 2] [x 19] "twice384w_cut_end" (run (x 1) 6) (run (x 2) 8) fun _ => pure (one "wide" (List.range 6) 8)
    else if at' "twice384w_join" then make [x 1, x 2] [x 3, x 30] "twice384w_join_end" (run (x 1) 8) (run (x 2) 6) fun _ => pure (one "narrow" (List.range 8) 6)
    else if at' "SET384w" && w % 256 == 9 then make [x 0] [] "next384w" (run (x 1) 9) (run (x 0) 6) (whole := [(x 1, 72)]) fun _ => pure (one "set" (List.range 9) 6)
    else if at' "GET384w" then make [x 0, x 1] [] "next384w" (run (x 1) 6) (run (x 0) 6) fun _ => pure (one "join" (List.range 6) 6)
    else none
  else
    let frame := top.filterMap fun k => (S.mem.getCell nD k).bind fun | .c v => some (Place.cell nD k, Val.c v) | _ => none
    let neon (own drop : List Loc) (stop : String) (must outs : List Watch) (j : Contract → Except String Judge) (pre : List (Place × Val) := []) : Option Made := some do
      let l := like own (drop ++ (List.range 32).flatMap fun r => [Loc.v r 0, Loc.v r 1])
      let ptrs := (own.filterMap S.regs.get).eraseDups
      let second := top.filter fun k => L == 9 && [6, 7, 8].all fun r => S.mem.getCell nD (k + r - 6) == S.regs.get (x r)      -- count, step and code follow
      let kept := frame.filter (fun e => second.all fun k => ![3, 4, 5].any fun d => e.1 == .cell nD (k + d)) ++
        top.filterMap fun k => (S.mem.getCell nD k).bind fun v => if ptrs.contains v then some (.cell nD k, .ptr (nD + 7 + ptrs.idxOf v) 0) else none
      let y ← infer p { entry := i, stop := to stop, ins := must, outs := some outs, like := some { l with pre := l.pre ++ kept }, keepOnly := false, gap := 4, pre }
      let job := { y.job with regions := y.job.regions.map fun r => { r with lo := r.lo / 8 * 8 } }      -- a word that is written in part counts as written
      let (c, fn) ← need "words" (check p job)
      pure [({ y with job, c, fn }, [], ← j c)]
    let of (c : Contract) (l : List Nat) := l.flatMapM fun r => ins c (x r) L
    let sve (stop : String) (pre : List (Place × Val)) (ins outs : List (Nat × Nat)) (parts : List (String × List (Nat × Nat) × Nat)) (regions : List Region := []) : Option Made := some do
      let pre := [(.reg spLoc, .ptr nD 0), (.reg (x 28), .ptr (nD + 1) 0)] ++ (if f.endsWith "s" then [(.reg (Loc.v 0 4), .c 0x101)] else []) ++ pre
      let ask (more : List (Nat × Nat)) := infer p { entry := i, stop := to stop, pre, regions, aligns := [(nD, 16, 0)], ins := ins.map fun e => .cell e.1 e.2, outs := some ((outs ++ more).map fun e => .cell e.1 e.2), gap := 4 }
      let y ← ask [(nD + 1, scratchAt + 47)] <|> ask []      -- INVERT loads this word without using it
      pure [(y, [], .most (parts.map fun e => ⟨baseOf e.1, e.2.1.map ins.idxOf, e.2.2⟩))]
    let masks := [(30, 2 ^ 57), (31, 2 ^ 58 - 1)].flatMap fun e => [0, 1].map fun l => (Place.reg (Loc.v e.1 l), Val.c (.ofNat 64 e.2))
    if at' ("products" ++ f) (if f == "384" then 1 else 0) || at' ("squares" ++ f) then      -- d, a and b of three products lie in the frame; a factor shares the base of a result that it is
      let square := at' ("squares" ++ f)
      let place (k : Nat) := S.mem.getCell nD (offset S spLoc / 8 + 20 + k)
      let ds := ([0, 3, 6].map place).eraseDups
      let base (k : Nat) := if ds.contains (place k) then nD + 2 + ds.idxOf (place k) else nD + 5 + k
      let element (k : Nat) := (List.range L).map (base k, ·)
      let factors (k : Nat) := element (k + 1) ++ if square then [] else element (k + 2)
      let last := [0, 3, 6].filter fun k => [3, 6].all fun j => j ≤ k || place j != place k
      sve (if f == "384" && !square then "products384_end" else s!"product{f}_done") (((List.range 9).filter fun k => !square || k % 3 != 2).map fun k => (.cell nD (20 + k), .ptr (base k) 0)) ([0, 3, 6].flatMap factors).eraseDups (last.flatMap element)
        (last.map fun k => ((if square then "sqr" else "mul") ++ (if k = 6 then "w" else ""), factors k, L))
    else if at' "TWICE521" 4 || at' "twice521" || at' "twice521_end" 2 then      -- σ, t and w in the scratch, and η in words
      let cells (b a : Nat) := (List.range' a 9).map (b, ·)
      let (σ, η, t, w) := (cells (nD + 1) scratchAt, cells (nD + 1) (scratchAt + 98), cells (nD + 1) (scratchAt + 10), cells (nD + 1) (scratchAt + 20))
      let d (k : Nat) := cells (nD + 2) (9 * k)
      let constants (a : Nat) := (List.range' a (45 - a)).map fun k => (Place.cell nD k, match S.mem.getCell nD (offset S spLoc / 8 + k) with | some (.c v) => Val.c v | _ => .any)
      let (x0, x1) := ((Place.reg (x 0), Val.ptr (nD + 2) 0), (Place.reg (x 1), Val.ptr (nD + 1) (.ofNat 64 (8 * scratchAt))))
      if at' "TWICE521" 4 then sve "twice521" (x1 :: (.reg (x 2), .ptr (nD + 2) 288) :: constants 42) (d 4 ++ d 5 ++ d 6 ++ d 7) (w ++ η) [("minus", d 7 ++ d 4, 9), ("wide", d 5, 9)] [⟨nD, 336, 360, false⟩]
      else if at' "twice521" then sve "twice521_end" (x1 :: constants 26) (σ ++ η ++ t ++ w) (σ ++ η ++ t ++ w) [("twice", σ ++ η ++ t ++ w, 36)] [⟨nD, 208, 360, false⟩]
      else sve "next521" (x0 :: x1 :: constants 42) (σ ++ η ++ t ++ w) (d 5 ++ d 7) [("narrow", η, 9), ("plus", w ++ σ, 9)] [⟨nD, 336, 360, false⟩]
    else if let some (y, d) := (pieces521.map fun y => (y, if y.name == "STEP521" then 9 else if y.name.endsWith "_end" then 2 else 0)).find? (fun y => at' y.1.name y.2) then
      let cells (b a : Nat) (n := 9) := (List.range' a n).map (Watch.cell b)
      let spot (k : Nat) := cells (nD + 1) (scratchAt + 10 * k)
      let room (k : Nat) := cells (nD + 2) (10 * k)
      let w := cells (nD + 1) (scratchAt + 80) 18
      let ptr (r b o : Nat) := (Place.reg r, Val.ptr b (.ofNat 64 o))
      let constants := (List.range' 26 19).map fun k => (Place.cell nD k, match S.mem.getCell nD (offset S spLoc / 8 + k) with | some (.c v) => Val.c v | _ => .any)
      let (stop, pre, ins, outs) := match y.name with
        | "twice521_small" => ("double521", [ptr (x 2) (nD + 2) 0], cells (nD + 2) 0 ++ cells (nD + 2) 27, spot 3)
        | "double521" => ("double521_end", [], (List.range 4).flatMap spot, (List.range 4).flatMap spot)
        | "double521_end" => ("next521", [ptr (x 0) (nD + 2) 0], spot 0 ++ spot 3, cells (nD + 2) 63)
        | "STEP521" => ("step521", [ptr (x 0) (nD + 2) 0, (.cell nD 20, .ptr (nD + 3) 0)], cells (nD + 3) 162, w)
        | "step521" => ("step521_end", [ptr (x 0) (nD + 2) 0, (.cell nD 21, .ptr (nD + 3) 72), (.cell nD 22, .ptr (nD + 4) 0)],
          (List.range 4).flatMap room ++ w ++ cells (nD + 3) 9 ++ cells (nD + 3) 0 ++ cells (nD + 4) 0 ++ cells (nD + 4) 9, (List.range 4).flatMap room ++ w)
        | _ => ("next521", [ptr (x 0) (nD + 2) 0, (.cell nD 20, .ptr (nD + 3) 0)], w, cells (nD + 3) 162)
      some do
        let ask (more : List Watch) := infer p {
                          entry := label y.name + d, stop := to stop, pre := [ptr spLoc nD 0, ptr (x 28) (nD + 1) 0, ptr (x 1) (nD + 1) (8 * scratchAt)] ++ pre ++ constants
                          regions := ⟨nD, 208, 360, false⟩ :: (if y.name == "step521" then [⟨nD, 168, 184, true⟩] else if y.name.toLower.startsWith "step" then [⟨nD, 160, 168, false⟩] else []), aligns := [(nD, 16, 0)], ins, outs := some (outs ++ more), gap := 4 }
        let z ← ask [.cell (nD + 1) (scratchAt + 47)] <|> ask []
        pure [(z, [], y.judge (baseOf "chain0") z.fn.nIn)]
    else if at' "three521" 3 then      -- d, a and b lie in the frame, then n, the step of b and the code
      let word (k : Nat) := S.mem.getCell nD (offset S spLoc / 8 + 20 + k)
      let (square, step, pairs) := (const S (x 5) == 13, const S (x 30) / 8, S.mem.getCell nD (offset S spLoc / 8 + 55) != some (.c 0))
      let base (k : Nat) := nD + 2 + [0, 1, 2].findIdx (word · == word k)
      let element (k j : Nat) := (List.range 9).map fun i => (base k, (if k = 2 then step else 9) * j + i)
      let factors (j : Nat) := element 1 j ++ if square then [] else element 2 j
      sve "three521_done" ((List.range 3).map (fun k => (.cell nD (20 + k), .ptr (base k) 0)) ++ [(.reg (x 5), .c (.ofNat 64 (const S (x 5)))), (.cell nD 24, .c (.ofNat 64 (8 * step))), (.cell nD 55, .c (if pairs then 256 else 0))] ++
          (List.range' 26 19).map fun k => (Place.cell nD k, match S.mem.getCell nD (offset S spLoc / 8 + k) with | some (.c v) => Val.c v | _ => .any))
        ((List.range 3).flatMap factors).eraseDups ((List.range 3).flatMap (element 0))
        ((List.range 3).map fun j => (if j < 2 then (if square then "sqr" else "mulq") else if square then "sqrl" else if pairs then "mult" else "mull", factors j, 9))
        [⟨nD, 0, 160, true⟩, ⟨nD, 160, 200, false⟩, ⟨nD, 208, 360, false⟩, ⟨nD, 440, 448, false⟩]
    else if at' "add521s" || at' "sub521s" then
      neon [x 1, x 2] [x 0, x 3] "carry521s_st" [] (regs (lanes 0 9)) (pre := masks) fun c => do pure (one (if at' "add521s" then "plus" else "minus") (← of c [1, 2]) 9)
    else if at' "SET521s" then neon [x 0, x 1] [x 3] "carry521s_st" (run (x 1) 9) (regs (lanes 0 9)) fun c => do pure (one "set" (← of c [1]) 9)
    else if at' s!"plus{f}" || at' s!"minus{f}" then
      neon [x 1, x 2] [x 0, x 3] (if at' s!"plus{f}" then s!"plus{f}_st" else s!"minus{f}_st") [] (regs (lanes 0 L)) fun c => do pure (one (if at' s!"plus{f}" then "openPlus" else "openMinus") (← of c [1, 2]) L)
    else if at' s!"GET{f}" then neon [x 1] [x 0, x 2, x 30] "reduce_st" (run (x 1) L) (regs (xs 15 9)) fun c => do pure (one "get" (← of c [1]) 9)
    else if L = 8 && at' s!"ADD{f}" then neon [x 1, x 2] [x 0, x 3] s!"ADD{f}_st" [] (regs (lanes 0 8)) fun c => do pure (one "plus" (← of c [1, 2]) 8)
    else if L = 8 && at' s!"SUB{f}" then neon [x 1, x 2] [x 0, x 3] s!"SUB{f}_st" [] (regs (lanes 0 8)) fun c => do pure (one "minus" (← of c [1, 2]) 8)
    else if L = 8 && at' s!"SET{f}" then make [x 0] [] s!"next{f}" (run (x 1) 9 ++ run (x 0) 8) (run (x 0) 8) (whole := [(x 1, 72)]) fun _ => pure (one "set" (List.range 9) 8)
    else if at' "single521" 2 then neon [x 0, x 1, x 2] [x 3, x 30] "product521_done" [] (run (x 0) 9) fun c => do pure (one "mul" (← of c [1, 2]) 9)
    else if at' "square521" then neon [x 0, x 1] [x 2, x 3, x 30] "product521_done" [] (run (x 0) 9) fun c => do pure (one "sqr" (← of c [1]) 9)
    else if at' "pair521_mul" || at' "pair521_square" then
      neon [x 0, x 1, x 2, x 6, x 7, x 8] [x 3, x 4, x 5, x 9, x 30] "product521_done" [] (run (x 0) 9 ++ run (x 6) 9) fun c => do
        pure (.wrap [] [⟨baseOf "mul", ← of c [1, 2], 9⟩, ⟨baseOf (if at' "pair521_mul" then "mulw" else "sqrw"), ← of c (if at' "pair521_mul" then [7, 8] else [7]), 9⟩])
    else if at' "ADD521" then neon [x 1, x 2] [x 0, x 3] "carry521_st" [] (regs (lanes 0 9)) fun c => do pure (one "plus" (← of c [1, 2]) 9)
    else if at' "SUB521" then neon [x 1, x 2] [x 0, x 3] "carry521_st" [] (regs (lanes 0 9)) fun c => do pure (one "minus" (← of c [1, 2]) 9)
    else if at' "SET521" then neon [x 0, x 1] [x 3] "carry521_st" (run (x 1) 9) (regs (lanes 0 9)) fun c => do pure (one "set" (← of c [1]) 9)
    else none

def field (name : String) (p n : Nat) : Field := if name == "521" || name == "521s" then ⟨name, 9, 9, 9, 20, p, n⟩ else ⟨name, if name == "384w" then 6 else 8, 6, 7, 15, p, n⟩

/-- The bytes that the entry takes off sp after the frame record. -/
def frame (p : Program) : Nat := (p.code.findSome? fun i => match i.mn with | .a (.addsub true false true 32 32 (.imm k)) => some k.toNat | _ => none).getD 0

/-- END clears 16 KiB of stack, or for n from 2 on as many pages as byte n − 2 of the word CHOICE says.  Routines on public data have the larger of the two. -/
def deep (r : Run) : Nat :=
  let n := (decode (r.prog.getLastD 0)).n
  let c := (r.consts.lookup 169).getD 0
  let pages := if n = 0 then max (c % 256) (c / 256 % 256) else if n = 1 then 0 else c / 256 ^ (n - 2) % 256
  if pages = 0 then 16384 else 4096 * pages

/-- The words CPU and PACE are not asked for, nor is CHOICE but by routines. -/
def unasked (r : Run) : List Nat := 109 :: 119 :: if r.asksChoice then [] else [169]
def call (p : Program) (F : Field) (r : Run) : Call := { r with consts := r.consts.filter (!(unasked r).contains ·.1), keeps := unasked r ++ r.keeps, entry := (p.labels.lookup ((if F.name.endsWith "s" then "Lm_run_sve" else if F.name.endsWith "w" then "Lm_run_words" else "Lm_run_neon") ++ F.name.take 3)).getD 0, stack := deep { r with consts := r.consts.filter (!(unasked r).contains ·.1) } + 16 + frame p }

def find (p : Program) (F : Field) (dit : W) (r : Run) (known : Array (Job × List Nat × Judge × Use)) (rs : List Ready := []) :=
  let g := call p F r
  discover p (bases.length + rs.length) (g.job (aapcs dit) p.data.length 0 []) (.inp g.nArg) (rule p F g (bases.length + rs.length)) known
    (rs.zipIdx.map fun r => ⟨bases.length + r.2, r.1.c, r.1.nArg, r.1.nOut⟩)
    fun u => g.secret || 0 < u.nOut

end NistP.Small.A64
