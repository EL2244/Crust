import NistP.Small.Served.Wiped
import NistP.Kernel.Written
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

/-- The machine with instruction label + i replaced by label' + j. -/
def swapped (p : Program) (label : String) (i : ℕ) (label' : String) (j : ℕ) : Program :=
  match p.labels.lookup label, p.labels.lookup label' with
  | some a, some b => { p with code := p.code.set (a + i) (p.code.getD (b + j) default) }
  | _, _ => p

def x86Found (p : Program) := [("ifma384", Dumps.ifma384), ("mulx384", Dumps.mulx384)].all fun x => X86.cleanOk p (X86.field x.1) x.2 (X86.field x.1).ifma

#control cleans : x86Found X86.machine = true
/-- Refused are another status, slots that stay, registers that stay, and a store into the elements. -/
#control refused_cleans : (x86Found (swapped X86.machine "Lu_leave" 1 "Lu_leave512_counted" 16) || x86Found (swapped X86.machine "Lu_leave512_slots" 0 "Lu_leave512_counted" 16) ||
    x86Found (swapped X86.machine "Lu_leave512_counted" 21 "Lu_leave512_counted" 16) || x86Found (swapped X86.machine "Lu_leave512_counted" 5 "Lu_leave512_counted" 16) || x86Found (swapped X86.machine "Lu_leave512" 9 "Lu_leave512_counted" 16) || x86Found { X86.machine with code := X86.machine.code.map fun i => { i with ops := i.ops.map fun | .imm 4032 => .imm 4096 | o => o } }) = false

end NistP.Small
