import NistP.Small.Text.Mulx384Any
import NistP.Small.Text.Neon521Any
import NistP.Kernel.Written
/-! # Controls: faults that show only for values of cpu or lengths that no list names -/
namespace NistP.Small.Text.AnyFaults
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym

def passes (P : Program) (D : Dump) (T : Table) (parts : List Fn) (jobs : List Job) (z : Aids) (lanes : List (ℕ × ℕ × List Lane)) (le : ℕ → ℕ → Bool) (a : ℕ) (short : Bool) : Bool :=
  let (n, r) := (stated D a short, T.length + parts.length)
  let (sums, paths, inl) := (taken a (jobs.map (·.sum) ++ outsides D n r), Expect.paths (Expect.api unit D.consts a n), pickTable (fun i => T.length ≤ i || [z.failed, z.status, z.byte, z.mark].contains i) (T ++ parts.map some) 0)
  runWays P rules sums (anyEntry D a n) [anyPaths a short paths] (fun _ => ()) (anyWays D a short paths) && Text.passes (survey [.mk
    { D, z, seam := T.length, pub := let w := (tableWords D a).2.1; fun key => 72 + key * w, size := sizes D a n } (context {} le (keyed lanes) .nil (keyed (infos D n r)) .nil) (·.ok inl 4 (keyed lanes)) (givenOver D a n)
    (pathEnv P rules sums (anyEntry D a n)) (anyEntry D a n) fun look S =>
      (anyPaths a short paths, anyAims a short paths (overAims a (outBytes D.form.size a) (bitsAny look (Expect.fine S) 0) (tree D.consts a n look S true) (tree D.consts a n look S false)))])
def seeded (l : List (String × String)) (x y : String) := l.map fun u => (u.1, if u.1 == "curve.c" then u.2.replace x y else u.2)

open C384 Mulx384 Seam.Mulx384 in
/-- Whether function a passes with y for x in curve.c; nothing if the text is unchanged or not read -/
def x86 (x y : String) (a : ℕ) (short : Bool) : Option Bool :=
  let text (x y : String) := named (Seam.field "mulx384").run <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3") (seeded (units'.take 4 ++ more ++ units'.drop 4) x y ++
    ("driver.c", anyCaller D (Mulx384.head 2) a 65571 2 3 short ++ anyShim D (runsFor D a (stated D a short)) Mulx384.free a short) :: heads ++ C.system) (10 + more.length)
  let P := text x y
  if P.funcs.length ≤ 1 || x != y && P.funcs == (text x x).funcs then none else some (passes P D T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) formatMulx384.le a short)
open C521 Neon521 Seam.Neon521 in
def a64 (x y : String) (a : ℕ) (short : Bool) : Option Bool :=
  let text (x y : String) := named (Seam.field "neon521").run <| C.Program.ofC (C.switches "gcc13 aarch64 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0") (seeded (units'.take 4 ++ more ++ units'.drop 4) x y ++
    ("driver.c", anyCaller (dump 4) (Neon521.head 4) a 67844 4 0 short ++ anyShim (dump 4) (runsFor (dump 4) a (stated D a short)) Neon521.free a short) :: heads ++ C.system) (10 + more.length)
  let P := text x y
  if P.funcs.length ≤ 1 || x != y && P.funcs == (text x x).funcs then none else some (passes P (dump 4) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) neon521.le a short)

def cut := "length < (size_t)c->size ? (int)length : c->size;"
def reads := "execute(c, op, m, 0, digest, 0, 0);"
def both := "  run(c, ONCE_BOTH, m, 0, 0, 0, 0);"
def fills := "  memcpy(m->w, c->constants, sizeof c->constants);"

#control passing : [x86 "a" "a" 2 true, x86 "a" "a" 2 false, x86 "a" "a" 3 true, a64 "a" "a" 2 true, a64 "a" "a" 2 false, a64 "a" "a" 0 false].all (· == some true)

/-- a length that loses its bit 4, one that is cut to 32 bits or at another size, a digest read from its second byte or from the signature, a shift that comes a byte early, and a length that decides the result are refused. -/
#control lengths : [x86 cut "length < (size_t)c->size ? (int)(length & 47) : c->size;" 2 true, x86 cut "(unsigned)length < (unsigned)c->size ? (int)(unsigned)length : c->size;" 2 false,
  x86 cut "length < 40 ? (int)length : c->size;" 2 true, x86 reads "execute(c, op, m, 0, digest + 1, 0, 0);" 2 true, x86 "  digest_of(c, m, digest, length);\n  return run(c, SCALARS" "  digest_of(c, m, signature, length);\n  return run(c, SCALARS" 3 true,
  a64 "if (8 * n > c->bits)" "if (8 * n + 8 > c->bits)" 2 true, x86 both (both ++ "\n  if (length >> 40) return 0;") 3 false].all (· == some false)

/-- a bit of cpu without a name that decides the result, changes PACE or a constant, and a MODE that loses DIT or gains a bit are refused. -/
#control values : [x86 both (both ++ "\n  if (c->constants[CPU] >> 20 & 1) return 0;") 3 false, x86 fills (fills ++ "\n  m->w[PACE] |= m->w[CPU] >> 19 & 2;") 0 false,
  x86 fills (fills ++ "\n  m->w[0] ^= m->w[CPU] >> 31;") 0 false, a64 fills (fills ++ "\n  m->w[MODE] &= ~(m->w[CPU] >> 12 & 8);") 0 false, a64 fills (fills ++ "\n  m->w[MODE] |= m->w[CPU] & 64;") 2 true].all (· == some false)

end NistP.Small.Text.AnyFaults
