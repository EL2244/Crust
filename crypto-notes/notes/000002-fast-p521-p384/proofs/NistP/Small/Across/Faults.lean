import NistP.Small.Across.Text.Mulx384
import NistP.Small.Across.Text.Ifma384
import NistP.Small.Text.Mulx384Laws
import NistP.Small.Text.Survey
/-! # Controls: callers that break what a call of the machine asks -/
namespace NistP.Small.Across.Faults
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Seam.Mulx384 Text.Mulx384

/-- Whether function a passes with the stand-in after an edit of curve.c; nothing if the text is unchanged or not read -/
def passes (a n : ℕ) (old new : String) (skew := 3) (rest := 3) : Option Bool :=
  let read (e : String → String) := Across.spanned <| C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew{skew}")
    ((units'.take 4 ++ more ++ units'.drop 4).map (fun u => (u.1, e u.2)) ++ ("driver.c", caller (dump 2) (head 2) [(a, n)]) :: heads ++ C.system) (10 + more.length)
  let P := read (·.replace old new)
  if P.funcs.length < 9 || old != new && P.funcs == (read id).funcs then none else
    some <| overPasses (P.with "fastp_run_mulx384" (stand (runsFor (dump 2) a n) Text.Mulx384.free (some (8 * (workWords - rest))))) (dump 2) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) formatMulx384.le a n
def sign := "  return run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);"

/-- the text passes; the memory at another place, PACE out of range, an output on the tables or in the memory, and a changed constant are refused. -/
#control callers : [passes 2 48 sign sign, passes 2 48 sign sign 3 4, passes 2 48 sign ("  m->w[PACE] = 32;\n" ++ sign),
    passes 1 0 "  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m, m->tables, d, 0, shared);" "  uint8_t *o = (uint8_t *)m->tables;\n  int r = run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m, m->tables, d, 0, o);\n  memcpy(shared, o, 48);\n  return r;",
    passes 2 48 sign "  uint8_t *o = (uint8_t *)(m->w + 7000);\n  int r = run(c, SIGN, m, c->store + c->base[SECRET], d, k, o);\n  memcpy(signature, o, 96);\n  return r;",
    passes 2 48 sign ("  m->w[0] ^= 1;\n" ++ sign)] = [some true, some false, some false, some false, some false, some false]

end NistP.Small.Across.Faults
