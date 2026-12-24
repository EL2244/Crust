import NistP.Small.Steady.TunedMulx384
import NistP.Small.Text.CoreNumbers384
/-! # Controls: faults that only a curve with routines meets -/
namespace NistP.Small.Text.Mulx384.Tuned
open Isa NistP.Edge C384 Seam.Mulx384

/-- The program with b for a in the code, under the driver d -/
def with' (a b d : String) (skew : ℕ) (one := false) : Program := C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew{skew}")
  ((units'.take 4 ++ more ++ units'.drop 4).map (fun u => (u.1, (if one then ["field384", "field521", "mulx521", "ifma384", "ifma521", "avx2384", "avx2521", "narrow384", "narrow521"] else []).foldl (fun s f => s.replace s!"&fastp_{f}," "&fastp_mulx384,") (u.2.replace a b))) ++ ("driver.c", d) :: heads ++ C.system) (10 + more.length)
def leaves (f : ℕ) (a b : String) : Bool :=
  let (E, n) := (dump 65538, if f = 2 then 48 else 0)
  let P := named "fastp_run_mulx384" (with' a b (leftCaller E (head 65538) f 66083 65538 3 false ++ texts E ++ anyShim E (runsFor E f n) free f false) 3)
  P.funcs.length < 9 || runWays P rules ((unread numberJobs).map (·.sum) ++ outsides E n (T.length + parts'.length)) (leftEntry E f n) (leftAfter E f false) (fanAfter f false) (fansAfter E f false fun j => 3 ≤ j && j < 3 + memoryWords)
def shows (a b : String) : Bool :=
  let P := with' a b (anyTimed 48 (Mulx384.head 2) (.replicate peerTables 0 ++ [(Mulx384.head 2).getD stampAt 0]) ++ texts D ++ "int fastp_machine(uint64_t *m, const uint8_t *in0, const uint8_t *in1, uint8_t *out);
int fastp_run_mulx384(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  __builtin_prefetch(program);
  if (tables) __builtin_prefetch(tables);
  return fastp_machine(m, in0, in1, out);
}\n") 2 true
  P.funcs.length < 9 || quietBy (anyPlan P ["fastp_machine"] ([0, 2, 5].map fun a => ((timing a).name, []))) P ["fastp_machine"] ([0, 2, 5].map fun a => ((timing a).name, [])) []
def key := "if (routine(c, BASE)) return run(c, KEY_BY"
def sign := "if (routine(c, BASE)) return run(c, SIGN_BY"
def ecdh := "  return run(c, routine(c, TIMES) ? ECDH_BY"

/-- A byte of d or k in the work area, only where CHOICE names a routine. -/
#control left : (leaves 0 "§" "§" && leaves 1 "§" "§" && leaves 2 "§" "§" && !leaves 0 key ("if (routine(c, BASE)) w->opaque[8400] = d[0];\n  " ++ key) &&
  !leaves 2 sign ("if (routine(c, BASE)) w->opaque[8400] = k[47];\n  " ++ sign) && !leaves 1 ecdh ("  if (routine(c, TIMES)) w->opaque[8400] = d[1];\n" ++ ecdh)) = true
/-- A branch on d or k there, and an address of the text that depends on d. -/
#control time : (shows "§" "§" && !shows key ("if (routine(c, BASE) && d[0]) drain();\n  " ++ key) && !shows sign ("if (routine(c, BASE) && k[0]) drain();\n  " ++ sign) &&
  !shows "KEY_BY, m, text_of(c)," "KEY_BY, m, text_of(c) + (d[0] & 1),") = true

end NistP.Small.Text.Mulx384.Tuned
