import NistP.Small.A64.Seeded
import NistP.Small.Check.ReturnA64
/-! # Injected faults on the way to the return and in the run that reads the digest: each is refused (as in Seeded; the last entry is the number of the run) -/
namespace NistP.Small.A64
open Isa

def endFaults : List (String × String × String × Nat) := [
  ("reverse", "and w5", "str x5, [sp, #360]\n  and w5, w5, w6", 148), ("return_kept", "ldp x19", "fmov x5, d31\n  cmp x5, #3\n  ldp x19, x20, [x29, #-144]", 148), ("reverse", "and w5", "strb w5, [x28, #800]\n  and w5, w5, w6", 148),
  ("reverse", "and w5", "mov x19, x5\n  str x19, [x29, #-144]\n  and w5, w5, w6", 148), ("CHECK", "ccmp", "nop\n  ccmp x5, #0, #4, cc", 2), ("return_kept", "ldp x29", "ldp x29, x9, [sp], #16", 2),
  ("return_kept", "ldp x29", "ldp x29, x30, [sp]", 99), ("return_kept", "mov sp", "mov sp, x29\n  ldp x29, x30, [sp], #16\n  ret", 3)]

def arrivesAll (p : Isa.Core.Program) (i : Nat) : Bool :=
  let (p, U, D) := (only plain p, setup384, Dumps.neon384)
  let rs := U.exits (U.contracts p D (publicInverts p U.F D.programs))
  ((findUnits p U rs [(0, (numbered D i).2 (forMode D 280))]).toOption.bind fun l => bareUnits (only quiet p) bases.length rs (l.map fun u => (u.1, u.2.1, ()))).any fun d =>
    d.ok && arrivePasses p (only quiet p) (cutAt p) U d D [(256, 0), (280, 1)] (numbered D i).1 (numbered D i).2

#eval judged ([148, 2, 3, 99].map ("END", "?", "", ·) ++ endFaults) arrivesAll

end NistP.Small.A64
