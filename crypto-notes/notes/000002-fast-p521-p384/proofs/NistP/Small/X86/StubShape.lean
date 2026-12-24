import NistP.Small.Check.Stub
/-! # What a stub passes to the machine -/
namespace NistP.Small.X86.StubCalls
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000

def onStack (d size : Nat) : Operand := .mem { base := some 4, disp := BitVec.ofNat 64 d, size }
def mov (a b : Operand) : Instr := { mn := .s .mov, ops := [a, b] }
def put (reg d w : Nat) : List Instr := [mov (.r reg 64) (.imm (BitVec.ofNat 64 w)), mov (onStack d 8) (.r reg 64)]

/-- The instructions before the call: constants (PACE from r11) and given cells into the memory at b, the program below it, the six arguments. -/
def setUp (r : Run) : List Instr :=
  let b := 16 * ((r.prog.length + 1) / 2)
  r.consts.flatMap (fun c => if c.1 = 119 then [mov (onStack (b + 952) 8) (.r 11 64)] else put 10 (b + 8 * c.1) c.2) ++
  r.prog.zipIdx.flatMap (fun w => put 0 (8 * w.2) w.1) ++
  r.memIn.zipIdx.flatMap (fun e => [{ mn := .v .vmovq, ops := [.v 0 128, .mem { base := some (if r.in1 = 0 then 2 else 1), disp := BitVec.ofNat 64 (8 * e.2) }] },
    { mn := .v .vmovq, ops := [onStack (b + 8 * e.1) 0, .v 0 128] }]) ++
  [mov (.r 9 64) (.r 7 64), if r.in1 = 0 then { mn := .s .xor, ops := [.r 8 32, .r 8 32] } else mov (.r 8 64) (.r 2 64), mov (.r 1 64) (.r 6 64),
    { mn := .s .lea, ops := [.r 2 64, onStack (b + 8 * memoryWords) 0] }, { mn := .s .lea, ops := [.r 6 64, onStack b 0] }, mov (.r 7 64) (.r 4 64)]

def target (i : Instr) : List Nat := i.ops.filterMap fun | .label (.code j) => some j | _ => none

/-- names: the labels of the stubs, which differ from those of the machine (stubs_f).  Stub i sets r11 to v and jumps to body k. -/
def entersAt (p : Program) (names : List (String × Nat)) (f : String) (i v k : Nat) : Bool :=
  (names.lookup (Stub.name f i)).any fun e => (names.lookup s!"L{f}_{k}").any fun l =>
    (p.code.drop e).take 3 == [{ mn := .s .nop }, mov (.r 11 32) (.imm (BitVec.ofNat 64 v)), { mn := .s .jmp, ops := [.label (.code l)] }]

/-- Up to its first call, body k has no jmp or ret, branches backward only, does not name r11 before `setUp`, ends with `setUp`, and calls fastprun_f. -/
def callsOn (p : Program) (names : List (String × Nat)) (f : String) (k : Nat) (r : Run) : Bool :=
  (names.lookup s!"L{f}_{k}").any fun l => (p.labels.lookup s!"fastprun_{f}").any fun m =>
    let code := p.code.drop l
    let before := code.takeWhile (·.mn != .s .call)
    let s := setUp r
    let n := before.length - s.length
    before.drop n == s && code[before.length]? == some { mn := .s .call, ops := [.label (.code m)] } &&
      ((before.take n).zipIdx l).all fun x => x.1.mn != .s .jmp && x.1.mn != .s .ret && (target x.1).all (fun j => l ≤ j && j ≤ x.2) &&
        x.1.ops.all fun | .r a _ => a != 11 | _ => true

end NistP.Small.X86.StubCalls
