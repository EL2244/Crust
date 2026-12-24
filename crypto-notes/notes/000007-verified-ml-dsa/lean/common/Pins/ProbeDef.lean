import Processor.Stmt
/-! Calls of small programs on a secret word, to test what a call on the processor model shows and refuses. -/
namespace MlDsa
open Lang Processor
open Isa.Core (Loc)
open Isa.A64 (xLoc zLoc fpcrLoc)

/-- Where the shell leaves a copy of the secret: a free register, a vector register, the last byte of the workspace, the lowest byte of
the stack, the zero flag, a general or a vector register that a C function preserves, or a place that does not show: k1 or x18, the upper
half of ymm0 or v8, the upper part of zmm0 or z0, MXCSR or FPCR; or the location for PF and AF. -/
inductive Spot | none | reg | vec | work | stack | flag | kept | low | side | high | wide | mode | parity
/-- The copy is there at the start, or after each call out and in what the model leaves open; the code is a number of so many bytes, low
byte first. -/
structure Probe where
  start : Bool
  spot : Spot
  (size code : Nat)

namespace Probe
variable (i : Bool) (p : Probe)
def target : Target := if i then Machine.a64 else Machine.x64
/-- SHAKE256 on one part at byte 0, the entry at byte 4, 32 bytes of stack and 56 of workspace. -/
def binary : Binary Unit := ⟨target i, ⟨.replicate 4 0 ++ (List.range p.size).map (p.code / 256 ^ · % 256), 32, [(0, .shake256, 1)]⟩, fun _ => (4, 56)⟩
def proc (_ : Unit) : Proc :=
  ⟨⟨"", 0, [], [some 8, some 0, none, none].map (⟨"", .u8, .sec, ·, false⟩), []⟩, .skip, .lit 0⟩
/-- The secret is 1 or 2^32 + 2. -/
def ins (b : Bool) : List Bytes := [if b then [2, 0, 0, 0, 1, 0, 0, 0] else [1, 0, 0, 0, 0, 0, 0, 0], [], [], []]
/-- The code is at 0. From io on: mldsa_io, the workspace at 24, the secret at 80, the stack below 128. fp is 8 bytes into the workspace. -/
def io : Nat := (p.size + 19) / 16 * 16
def place : Place := let T := target i
  ⟨0, p.io, p.io + 24, [p.io + 80, 0, 0, 0], [7, 480, 488], 500, fun r => .ofNat 64 <|
    if r = T.sp then p.io + (if i then 128 else 120) else if r = T.fp then p.io + 32 else if some r = T.link then 500 else
      if r ∈ T.own then r else [p.io, p.io + 24, p.io + 80].getD (T.args.idxOf r) 0⟩
def smear (s : State) : State :=
  let v := load s.mem (p.io + 80) 8
  let reg (x a : Loc) (v : Nat) : State := { s with reg := fun l => if l = (if i then a else x) then .ofNat 64 v else s.reg l }
  let mem (a : Nat) : State := { s with mem := Machine.splice s.mem a [v % 256] }
  match p.spot with
  | .none => s
  | .reg => reg 10 (xLoc 9) v
  | .vec => reg (.v 0 0) (.v 0 0) v
  | .kept => reg 12 (xLoc 20) v
  | .low => reg 5 (.v 8 0) v
  | .side => reg (.k 1) (xLoc 18) v
  | .high => reg (.v 0 2) (.v 8 1) v
  | .wide => reg (.v 0 4) (.v 0 2) v
  | .parity => reg Machine.parity Machine.parity v
  | .mode => reg .mxcsr fpcrLoc (v % 4)
  | .flag => reg .zf zLoc (v % 2)
  | .work => mem (p.io + 79)
  | .stack => mem (p.io + if i then 96 else 88)
def shell : Shell Unit where
  place _ _ := p.place i
  start _ ins :=
    let words (l : List Nat) := l.flatMap fun x => [x % 256, x / 256, 0, 0, 0, 0, 0, 0]
    let m := (p.binary i).I.bytes ++ .replicate (p.io - 4 - p.size) 0 ++ words [7, 480, 488, 0, 0, 0, 0, 0, 0, 0] ++ ins.flatten ++
      words [0, 0, 0, 0, 500, 0, 0]
    let s := ⟨(p.place i).regs, Machine.splice (fun _ => 0) 0 m, 4⟩
    if p.start then p.smear i s else s
  junk _ _ s := if p.start then s else p.smear i s
/-- An oracle whose answer follows its input. -/
def oracle : Oracle := fun q _ => .ofNat 256 q.2.1.sum
end Probe
end MlDsa
