import NistP.Small.Whole.Ifma521
import NistP.Small.Whole.Ifma384
import NistP.Small.Whole.Avx2384
import NistP.Small.Text.AnyFaults
/-! # Controls: the checks refuse programs and texts with a fault around the routines -/
namespace NistP.Small.Text.Faults
open NistP.Edge

/-- Word k of program c, with these bits flipped -/
def flipped (D : Dump) (c k x : ℕ) : Dump := { D with programs := D.programs.modify c (·.modify k (· ^^^ x)) }
def dumps : List Dump := [Ifma384.Tuned.dump 65601, Ifma521.Tuned.dump 73729, Avx2384.Tuned.dump 65826]
def runs (D : Dump) : List ℕ := [0, 1, 2, 15, 16] ++ if D.has 6 then [] else [18]

/-- the programs as they are pass; with another slot for the result or an operand of BASE, TIMES, DIVIDE or PAIR they do not. -/
#control programs : dumps.all fun D => (runs D).all fun i => D.tapeOk i && (D.run i).prog.zipIdx.all fun (w, k) =>
  w % 256 < 31 || 34 < w % 256 || ([17, 33] ++ if w % 256 = 31 then [] else [49]).all fun j => !(flipped D (D.place i) k (2 ^ j)).tapeOk i

def faulty (units heads : List (String × String)) (driver a b : String) : Program :=
  ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
    (units.map (fun f => (f.1, f.2.replace a b)) ++ ("driver.c", joint 0 driver) :: heads ++ C.system) (units.length + 1)

section
open C384 Seam.Ifma384 Ifma384
def ifma (a n : ℕ) (x y : String) : Bool :=
  let P := faulty (units'.take 4 ++ more ++ units'.drop 4) heads (Tuned.driver 65601 a n) x y
  P.funcs.length < 9 || overOk P (Tuned.dump 65601) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le a n

/-- the texts pass; the wrong program, no check of the point, the point in another slot, tests left out, and another pace do not. -/
#control calls : [(0, 0), (1, 0), (2, 48), (3, 48)].all (fun c => ifma c.1 c.2 "§" "§") && [ifma 0 0 "run(c, KEY_BY," "run(c, ECDH_BY,", ifma 2 48 "run(c, SIGN_BY," "run(c, KEY_BY,",
  ifma 1 0 "run_if(routine(c, TIMES), c, POINT_CHECK, m)" "0", ifma 3 48 " || run(c, POINT_CHECK, m, 0, 0, 0, 0)" "", ifma 1 0 "POINT = DIGITS_AT / SLOT" "POINT = DIGITS_AT / SLOT - 1",
  ifma 3 48 "!is_zero(SLOT_AT(m, T2)) && !sum_by" "!sum_by", ifma 3 48 " && !is_zero(SLOT_AT(m, T3))) return compare(c, m);\n    m =" ") return compare(c, m);\n    m =",
  ifma 0 0 "NO_LOOPS | more |" "more |", ifma 3 48 "!sum_by(c, m)" "(sum_by(c, m), 1)", ifma 3 48 "    m = memory_of(c, w); /* inconclusive */" ""].all (!·)

def any (a : ℕ) (x y : String) : Bool :=
  let D := Tuned.dump 65601
  let P := named "fastp_run_ifma384" <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0") (AnyFaults.seeded (units'.take 4 ++ more ++ units'.drop 4) x y ++
    ("driver.c", anyCaller D (Tuned.head 65601) a 83041 65601 0 false ++ texts D ++ anyShim D (runsFor D a 48) Ifma384.free a false) :: heads ++ C.system) (10 + more.length)
  P.funcs.length < 9 || AnyFaults.passes P D T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le a false

/-- for all values of cpu verification passes; it does not if the routines see other bits of PACE than cpu gives, or if later runs have a PACE for which they are not proved. -/
#control paces : any 3 "§" "§" && any 4 "§" "§" && [any 3 "!sum_by(c, m)" "!(m->w[PACE] ^= RUNS, sum_by(c, m))", any 4 "!sum_by(c, m)" "!(m->w[PACE] ^= PACED, sum_by(c, m))",
  any 3 "    m = memory_of(c, w); /* inconclusive */" "", any 4 "    run(c, COMPARE" "    m->w[PACE] |= PAIRED;\n    run(c, COMPARE"].all (!·)
end

section
open C384 Seam.Avx2384 Avx2384
def avx2 (x y : String) : Bool :=
  let P := faulty (units'.take 4 ++ more ++ units'.drop 4) heads (Tuned.driver 65826 3 48) x y
  P.funcs.length < 9 || overOk P (Tuned.dump 65826) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) le 3 48

/-- verification by the routines for public numbers passes; without their run, or with it on the machine of the field, it does not. -/
#control opened : avx2 "§" "§" && [avx2 "if (opens(c)) fastp_run_open384" "if (0) fastp_run_open384",
  avx2 "fastp_run_open384(c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, m->w," "execute(c, c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, m,"].all (!·)
end

end NistP.Small.Text.Faults
