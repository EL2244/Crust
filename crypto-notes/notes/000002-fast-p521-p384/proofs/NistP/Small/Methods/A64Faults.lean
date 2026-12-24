import NistP.Small.A64.Seeded
import NistP.Small.Methods.Data
/-! # Injected faults under methods on AArch64: each is refused (as in A64/Seeded; the last entry: field, the dump under a method, the run) -/
namespace NistP.Small.A64
open Isa Dumps

def cases := [("384", neon384x1, 1), ("384", neon384x6, 1), ("521", neon521x9, 1), ("521s", sve521x6, 1), ("384w", words384x9, 1), ("384", neon384x9, 17),
  ("384", { neon384x1 with programs := neon384x2.programs }, 1), ("521s", { sve521x6 with programs := sve521x7.programs }, 1), ("384w", { words384x9 with programs := words384x10.programs }, 1),
  ("384", { neon384x9 with writers := neon384x6.writers }, 17), ("384w", words384x1, 1)]

def played (p : Isa.Core.Program) (k : Nat) : Bool :=
  let (f, D, i) := cases.getD k default
  let U := ((fields.lookup f).getD (setup384, D)).1
  let p := if f.endsWith "s" then p else only plain p
  ((findUnits p U [] [(0, (forMode D 280).run i)]).toOption.bind (U.plan (only (offered 0) p) [])).any fun d =>
    d.ok && programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D [(280, 0)] i

/- The text as it is passes in the first six cases; a line in place of itself leaves it so, and the program or the writer of another method is refused. -/
#eval judged ((List.range 6).map ("END", "?", "", ·) ++ (List.range' 6 4).map ("DIGITS", "mov x13, #0", "mov x13, #0", ·) ++ [
  ("DIGITS", "str x13", "str x13, [x0, #2]\n  add x0, x0, #8", 1), ("DIGITS", "add x0, x28", "add x0, x28, x0, lsl #2", 0), ("DIGITS", "and x14, x14, #15", "and x14, x14, #14", 2), ("DIGITS", "lsl x10", "lsl x10, x8, x5", 3),
  ("DIGITS", "and x15", "and x15, x12, #3", 4), ("scan384", "ushr v20", "ushr v20.4h, v20.4h, #2", 1), ("scan384_negate", "sbfx", "tbz x5, #0, Lm_scan384_negate_st", 0),
  ("scan521s_negate", "sub v0", "nop", 3), ("scan384w_negate", "bic", "nop", 4), ("step384w", "sub x0", "nop", 10), ("pair521", "smlal", "nop", 2), ("products384", "smlal2", "nop", 5), ("END", "movi v7", "nop", 1)]) played

end NistP.Small.A64
