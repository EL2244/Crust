import Isa.Sem
/-! # Programs with only some of their instructions -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.A64

def trap : Instr := { mn := .a .udf }
/-- The program with traps in place of the instructions that fail q. -/
def only (q : Instr → Bool) (p : Program) : Program := { p with code := p.code.map fun i => if q i then i else trap }

/-- What may run before DIT holds: no barrier, and no load but that of the flags of the processor. -/
def early (i : Instr) : Bool :=
  i.mn == .a (.ld 8 false true 10 (.off 28 1032)) || !(i.mn matches .a (.barrier _)) && (sem i).any fun μ => μ.acc.all (!·.load)
def writes (i : Instr) : Bool := (sem i).any fun μ => μ.sets.any (·.1 == ditLoc) || μ.undef.contains ditLoc
/-- DIT is not written, but with 1. -/
def steady (i : Instr) : Bool := !writes i || i.mn == .a (.msrImm .dit 1)
/-- What a processor runs that has DIT only if bit 3 of the word MODE is set, and sb only with bit 4 (part of the statements). -/
def offered (mode : Nat) (i : Instr) : Bool :=
  (mode.testBit 3 || !writes i && !(i.mn matches .a (.mrs _ .dit))) && (mode.testBit 4 || i.mn != .a (.barrier .sb))

/-- The place of autiasp, which the text has as the nop on the way to the return (part of the statements). -/
def authAt (p : Program) : Nat := let r := (p.labels.lookup "Lm_return").getD 0; r + (p.code.drop r).findIdx (·.mn == .a .nop)
/-- The program with a trap there (part of the statements). -/
def cutAt (p : Program) : Program := { p with code := p.code.set (authAt p) trap }
/-- Neither DIT nor sb nor nop -/
def quiet (i : Instr) : Bool := offered 0 i && i.mn != .a .nop

end NistP.Small.A64
