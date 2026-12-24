import NistP.Small.Across.StandsTwo
import NistP.Small.Across.Routed.Avx2384
/-! # Controls: each program goes to its own symbol -/
namespace NistP.Small.Across.Avx2384.Tuned
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Seam.Avx2384
open Text.Avx2384 hiding dump head hunt
open Text.Avx2384.Tuned

def E := dump 65826
def passes (old new : String) (rest := 3) : Option Bool :=
  let read (e : String → String) := opened <| Across.spanned <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3")
    ((units'.take 4 ++ Text.Avx2384.more ++ units'.drop 4).map (fun u => (u.1, e u.2)) ++ ("driver.c", caller E (head 65826) [(3, 48)] ++ texts E) :: heads ++ C.system) (10 + Text.Avx2384.more.length)
  let (P, F) := (read (·.replace old new), @standFor (.unwiped (.routed E (below 256 (X86.Routine.pacesAt E 0 0)))) E Text.Avx2384.free (some (8 * (workWords - rest))) 3 48)
  if P.funcs.length < 9 || old != new && P.funcs == (read id).funcs then none else
    some <| overPasses ((P.with "fastp_run_avx2384" (F false)).with "fastp_run_open384" (F true)) E T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le 3 48
def call := "fastp_run_open384(c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, m->w, 0, 0, 0, 0);"

/-- the text passes; the program that opens on the machine of the field, another program or END 1 alone on fastp_run_open384, END 1 alone on the machine, and the memory at another place are refused. -/
#control symbols : [passes call call, passes call "execute(c, c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, m, 0, 0, 0, 0);",
    passes call (call ++ " if (opens(c)) fastp_run_open384(c->store + c->start[POINT_CHECK], m->w, 0, 0, 0, 0);"),
    passes "compare(c, m);\n    m = memory_of(c, w);" "compare(c, m);\n    { static const uint64_t end[1] = {256}; fastp_run_open384(end, m->w, 0, 0, 0, 0); }\n    m = memory_of(c, w);",
    passes "compare(c, m);\n    m = memory_of(c, w);" "compare(c, m);\n    clear(c, m);\n    m = memory_of(c, w);", passes call call 4] = [some true, some false, some false, some false, some false, some false]

end NistP.Small.Across.Avx2384.Tuned
