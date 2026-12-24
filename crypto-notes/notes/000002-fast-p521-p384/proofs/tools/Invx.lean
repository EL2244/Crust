import NistP.Small.Check.X86Inv
import Isa.Sym.Infer
import Isa.Text
import Isa.Word.Text
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Small NistP.Small.X86 NistP.Word Isa.Word
/-- invx FILE.S DUMP OUT.fn: cuts the parts of INVERT out of the code.  invx FILE.S DUMP OUT.fn GROUPS SCALE: also tries the instructions of the dump.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let file :: dump :: out :: more := args | return 2
  let p := (← readFiles [file] false).prog
  let D := Dump.parse (← IO.FS.readFile dump)
  let B := p.data.length
  let l (s : String) (d : Nat := 0) := (p.labels.lookup ("Lu_" ++ s)).getD 0 + d
  let after (i : Nat) (q : Instr → Bool) := i + (p.code.drop i).findIdx q
  let cells (a k : Nat) : List Watch := (List.range k).map fun i => .cell B (a + i)
  let ptr (r w : Nat) : Place × Val := (.reg r, .ptr B (.ofNat 64 (8 * w)))
  let con (r : Nat) (v : Int) : Place × Val := (.reg r, .c (.ofInt 64 v))
  let consts := D.constants.zipIdx.take 80 |>.map fun e => (Place.cell B e.2, Val.c (.ofNat 64 e.1))
  let zero (a k : Nat) := (List.range k).map fun i => (Place.cell B (a + i), Val.c 0)
  let cut (entry : Nat) (stop : Stop) (pre : List (Place × Val)) (ins outs : List Watch) : IO Fn := do
    let x ← IO.ofExcept (infer p { entry, stop, regions := [⟨B, 0, 4000, true⟩], pre := ptr 14 0 :: consts ++ pre, ins, outs := some outs })
    let some f := (normAt false .nil 0 x.fn ins.length ((List.range x.fn.nIn).map fun i => if i < ins.length then whole (.n i) else [])).bind (flatten .nil 0) | throw (.userError "flatten")
    pure f
  let regs (l : List Nat) : List Watch := l.map .reg
  let limbs (lane k : Nat) : List Watch := (List.range k).map fun i => .cell B (308 + 4 * i + lane)
  let all (r : Nat) (v : List Nat) := v.zipIdx.map fun e => con (Loc.v r e.2) e.1
  let four (x : Nat) := [x, x]
  let dec := after (l "invert_group") fun x => x.mn == .s .dec
  let row (lane m bias : Nat) := cut (l "invert_group" 6) (.at dec) (con 13 (8 * topOf (D.constant 0) + 8) :: all 11 (four (2 ^ 62 - 2 ^ 32)) ++ all 12 (four bias) ++ all 13 (four (D.constants.getD (m + 9) 0)) ++ all 14 (four (2 ^ 32)) ++ all 15 (four (2 ^ 30 - 1)) ++
      (first30 (D.constant (m / 10))).zipIdx.map fun e => (.cell B (400 + e.2), .c e.1))
    (regs [Loc.v 4 0, Loc.v 5 0] ++ limbs lane 18 ++ limbs (lane + 1) 18) (limbs lane 18 ++ cells (304 + lane) 1 ++ if lane = 2 then regs [Loc.v 6 0] else [])
  let steps := l "invert_steps"
  let fin := l "invert_enough" 2
  let last := l "invert_last"
  let words := l "invert_words"
  let red (m : Nat) := cut (l "reduce") .ret [ptr 7 160, ptr 6 210, ptr 2 m, ptr 8 304] (cells 210 9) (cells 160 9)
  let fns := [("first", ← cut (l "invert_group" 6) (.at steps) [] (regs [8, 9]) (regs [6, 7, 9, 10])),
    ("step", ← cut (l "invert_idle") (.at (l "invert_idle" 10)) [con 5 63] (regs [6, 7, 12]) (regs [6, 7, 12])),
    ("last", ← cut fin (.at dec) [] (regs [6, 7, 9, 10] ++ limbs 0 2 ++ limbs 1 2) (regs [0, 3, 1, 2, 8, 9])),
    ("sign", ← cut (last + 5) (.at (words - 1)) [] (limbs 0 1) (regs [0])),
    ("exact", ← row 0 0 0),
    ("enter", ← cut (l "invert_split") (.at (after (l "invert_split") (·.mn == .v .vpbroadcastq))) [ptr 6 160, ptr 2 0, con 1 0, con 8 0] (cells 160 9) (limbs 1 18)),
    ("leave", ← cut words (.at (after words (·.mn == .v .vmovq))) (zero 382 1 ++ zero 386 1) (limbs 2 18) (cells 210 9)),
    ("high", ⟨9, [], []⟩),
    ("test", ← cut (last - 3) (.at (last - 1)) [] (regs [Loc.v 10 1]) (regs [Loc.zf])),
    ("modP", ← row 2 0 0), ("modN", ← row 2 40 0), ("reduceP", ← red 0), ("reduceN", ← red 40), ("endP", ← row 2 0 (2 ^ 29)), ("endN", ← row 2 40 (2 ^ 29))]
  IO.FS.writeFile out (String.join (fns.zipIdx.map fun e => fnText e.2 e.1.1 e.1.2))
  if let [N, s] := more then
    let C := if D.form.bits = 384 then NistP.params384 else NistP.params521
    let t := invTable (fns.map (some ·.2)) N.toNat! C.p C.n (2 ^ s.toNat!)
    let k := passesFound p C
    IO.println s!"table {Inv.tableOk t}, passes {passesOk p t C k}, {(inverts D).map fun w => invertOk p t C N.toNat! k (invertFound p k (D.constants, w))}"
  return 0
