import NistP.Small.Across.Routed
import NistP.Small.Across.Routed.Ifma384
/-! # Controls: the crossing over routines -/
namespace NistP.Small.Across.Ifma384.Tuned
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Seam.Ifma384
open Text.Ifma384 hiding dump head hunt
open Text.Ifma384.Tuned

def E := dump 66115
@[reducible] def pace (v : ℕ) : Paces := .routed E (below 512 (X86.Routine.pacesAt E 1 v))
def passes (v a n : ℕ) (old new : String) : Option Bool :=
  let read (e : String → String) := Across.spanned <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3")
    ((units'.take 4 ++ Text.Ifma384.more ++ units'.drop 4).map (fun u => (u.1, e u.2)) ++ ("driver.c", caller E (head 66115) [(a, n)] ++ texts E) :: heads ++ C.system) (10 + Text.Ifma384.more.length)
  let P := read (·.replace old new)
  if P.funcs.length < 9 || old != new && P.funcs == (read id).funcs then none else
    some <| overPasses (P.with "fastp_run_ifma384" (@stand (pace v) (runsFor E a n) Text.Ifma384.free (some (8 * (workWords - 3))))) E T parts' numberJobs aids (C384.numbers ++ Seam.lanes D T.length) le a n
def key := "if (routine(c, BASE)) return run(c, KEY_BY"

/-- the text passes; the values of PACE of the other routine, PACE without NO_INVERT, and another word CHOICE in the memory are refused. -/
#control callers : [passes 1 0 0 key key, passes 1 3 48 key key, passes 0 0 0 key key, passes 0 3 48 key key, passes 1 0 0 "NO_LOOPS | more |" "NO_LOOPS |",
    passes 1 0 0 key ("m->w[CHOICE] ^= 1; " ++ key)] = [some true, some true, some false, some false, some false, some false]
/-- room for the routines passes; that without routines, a page less, and a depth off the alignment do not; nor do values of PACE that are not proved. -/
#control room : (let c := E.choice; [@roomy (pace 1) E (depth86 c) (room86 c), @roomy (pace 1) E (depth86 c) stack86, @roomy (pace 1) E (depth86 c) (room86 c - 4096), @roomy (pace 1) E (depth86 c) (room86 c + 8),
    agree E (X86.Routine.pacesAt E 1 1), agree E fun i => if i = 8 then [] else X86.Routine.pacesAt E 1 1 i]) = [true, false, false, false, true, false]

end NistP.Small.Across.Ifma384.Tuned
