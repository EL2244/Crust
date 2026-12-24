import NistP.Small.Choice.Mulx384
import NistP.Kernel.Written
/-! # Controls: faults that show only under a wrong word CHOICE -/
namespace NistP.Small.Text.Choice
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym C384 Mulx384 Seam.Mulx384

/-- Whether the check passes with y for x in curve.c, for the word v; nothing if the text is unchanged or not read -/
def passes (x y : String) (v := (Tuned.head 65538).getD 169 0) : Option Bool :=
  let text (x y : String) := named "fastp_run_mulx384" <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3")
    (spelled ((units'.take 4 ++ more ++ units'.drop 4).map fun u => (u.1, if u.1 == "curve.c" then u.2.replace x y else u.2)) ++ ("driver.c", driver D (Mulx384.head 2) Mulx384.free 66083 65538 3 false) :: heads ++ C.system) (10 + more.length)
  let (P, r, lanes) := (text x y, T.length + parts'.length, numbers ++ Seam.lanes D T.length)
  let (sums, paths, inl) := (taken 4 (numberJobs.map (·.sum) ++ outsides D 48 r), Expect.paths ((trees D.consts 48).tree false unit), pickTable (fun i => T.length ≤ i || [aids.failed, aids.status, aids.byte, aids.mark].contains i) (T ++ parts'.map some) 0)
  let walked := paths.map fun π => (tests false π).map (·.1)
  if P.funcs.length ≤ 1 || x != y && P.funcs == (text x x).funcs then none else some (runWays P rules sums (anyEntry D 4 48) [walked] (fun _ => ()) (ways D false v paths) && Text.passes (survey [.mk
    { D, z := aids, seam := T.length, pub := let w := (tableWords D 4).2.1; fun key => 72 + key * w, size := sizes D 4 48 } (context {} format384.le (keyed lanes) .nil (keyed (infos D 48 r)) .nil) (·.ok inl 4 (keyed lanes)) (givenOver D 4 48)
    (pathEnv P rules sums (anyEntry D 4 48)) (anyEntry D 4 48) fun look S => (walked, aims false (bitsAny look (Expect.fine S) 0) (cutBits (tree D.consts 4 48 look S false)))]))

def resort := "  return fastp_verify(storage, w, k->point, digest, length, signature);"

#control passing : passes "a" "a" == some true

/-- another right word, a last resort that accepts or goes on under a wrong word, a test of part of the word, and a first part that reads CHOICE are refused. -/
#control wrong_words : [passes "a" "a" 0, passes resort "  return !fastp_verify(storage, w, k->point, digest, length, signature);",
  passes "const uint8_t *signature) {\n  const curve *c = usable_by(storage);\n  if (!c) return 1;" "const uint8_t *signature) {\n  const curve *c = usable_by(storage);\n  if (!c) return 0;",
  passes "  const curve *c = usable(storage);\n  return c &&" "  const curve *c = usable(storage);\n  if (c && !(c->constants[CHOICE] & 255)) return c;\n  return c &&",
  passes "  run(c, PREPARED, m" "  if (routine(c, TIMES)) return 0;\n  run(c, PREPARED, m", passes "  run(c, PREPARED, m" "  SLOT_AT(m, T1)[0] ^= c->constants[CHOICE];\n  run(c, PREPARED, m"].all (· == some false)

end NistP.Small.Text.Choice
