import NistP.Small.Whole.Detected.Ifma384
import NistP.Small.Whole.Detected.Avx2384
/-! # Controls: faults that show only with TUNED, in an overlap, a short digest or a build that leaves a field out -/
namespace NistP.Small.Text.Detected
open NistP.Edge C384

def faulty (units heads : List (String × String)) (switch driver a b : String) : Program :=
  ahead <| C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0 {switch}")
    (units.map (fun f => (f.1, f.2.replace a b)) ++ ("driver.c", joint 0 driver) :: heads ++ C.system) (units.length + 1)

open Seam.Ifma384 Ifma384 in
def ifma (a n : ℕ) (out x y : String) : Bool :=
  let P := faulty (units'.take 4 ++ more ++ units'.drop 4) heads "" (Detected.driver 65601 66115 a n out) x y
  P.funcs.length < 9 || overOk P (Detected.dump 65601 66115) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le a n
open Seam.Avx2384 Avx2384 in
def avx2 (switch : String) (u : ℕ) : Bool :=
  let P := faulty (units'.take 4 ++ more ++ units'.drop 4) heads switch (Detected.driver u 65571 0 0 "own") "§" "§"
  P.funcs.length < 9 || overOk P (Detected.dump u 65571) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le 0 0

def early := "  if (k->stamp != c->stamp) return refuse(c, shared);"
def behind := "    if (scalars(c, m, digest, length, signature)) return 1;\n    if (!is_zero"

/-- the texts pass; an output that is zeroed before the run, where it lies on d, and a read behind a short digest do not. -/
#control calls : ifma 5 0 "d" "§" "§" && ifma 3 32 "own" "§" "§" && ifma 5 0 "own" early (early ++ "\n  if (c->constants[CPU] & FASTP_TUNED) memset(shared, 0, c->size);") &&
  !ifma 5 0 "d" early (early ++ "\n  if (c->constants[CPU] & FASTP_TUNED) memset(shared, 0, c->size);") && !ifma 3 32 "own" behind ("    m->w[PACE] |= digest[c->size - 1] & 0;\n" ++ behind)

/-- Zen 4 without IFMA gets avx2 with its routines: not in a full build, and not without them. -/
#control builds : avx2 "FASTP_NO_IFMA" 65570 && !avx2 "" 65570 && !avx2 "FASTP_NO_IFMA" 66082

end NistP.Small.Text.Detected
