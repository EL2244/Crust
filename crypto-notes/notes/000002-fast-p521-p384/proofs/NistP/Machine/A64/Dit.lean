import Isa.A64.Abi
import NistP.Machine.Strict.Order
/-!
# Calls under PSTATE.DIT

The order of the write of DIT, its barrier and the rest of a call (trusted: this is a statement).
-/
namespace Isa.A64
open Isa Isa.Core X86

inductive Phase where
  | before | written | half | on | after
  deriving DecidableEq, Repr

def writesDit (i : Instr) : Bool := (Isa.Core.sem i).any fun μ => μ.sets.any (·.1 == ditLoc) || μ.undef.contains ditLoc

/-- What may run without DIT: the landing pad, the frame record, the copy of DIT in x9, its store and its clearing, the return. -/
def aside (i : Instr) : Bool :=
  match i.mn with
  | .a .nop | .a .ret | .a (.mrs 9 .dit) | .a (.movw .movz true 9 0 0) | .a (.st 8 9 (.off 32 _)) | .a (.stp 8 29 30 (.pre 32 _)) | .a (.ldp 8 29 30 (.post 32 _))
  | .a (.addsub false false true 29 32 (.imm 0)) => true
  | _ => false

/-- `msr dit, #1`, at once `sb` or `dsb` and `isb`, then anything up to the next write of DIT; before and after, `aside` only. -/
def ditStep (ph : Phase) (i : Instr) : Option Phase :=
  match ph with
  | .before => if i.mn == .a (.msrImm .dit 1) then some .written else if aside i then some .before else none
  | .written => if i.mn == .a (.barrier .sb) then some .on else if i.mn == .a (.barrier .dsb) then some .half else none
  | .half => if i.mn == .a (.barrier .isb) then some .on else none
  | .on => some (if writesDit i then .after else .on)
  | .after => if aside i then some .after else none

def DitOrdered (is : List Instr) : Prop := is.foldlM ditStep .before = some .after

/-- `Aapcs` for callers whose DIT is 0 or 1, as on a processor, and the instructions of each call keep this order. -/
def UnderDit (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
    (stack : (Loc → W) → List Byte → List Byte),
    ∀ s u, Pre env p g s → (s.reg ditLoc).toNat < 2 →
      DitOrdered (instrsOf env (trace (addrs g s.reg))) ∧
      ∃ n s', run env n u s = some (s', trace (addrs g s.reg)) ∧
        Post g s s' ∧
        spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧
        (∀ e ∈ trace (addrs g s.reg), Safe env p g s.reg e) ∧
        (g.clears = true →
          (∀ l, l ≠ ret → s'.reg l = regs s.reg (s.mem.bytes (floor g s.reg) g.stack) l) ∧
          s'.mem.bytes (floor g s.reg) g.stack = stack s.reg (s.mem.bytes (floor g s.reg) g.stack))

end Isa.A64
