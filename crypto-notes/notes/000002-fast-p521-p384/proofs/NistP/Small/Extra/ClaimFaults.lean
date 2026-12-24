import NistP.Small.Extra.Claims.Mulx384
/-! # Faults in verify_even and check_claim that the checks refuse -/
namespace NistP.Small.Extra.Mulx384.Claims
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text C384 U384 Seam.Mulx384 Text.Mulx384
set_option maxRecDepth 100000

/-- The program of call a, with one edit in public.h -/
def edited (a n : ℕ) (old new : String) : Program :=
  let G := claimForm (dump 2) a n
  ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3") (units'.take 4 ++ Text.Mulx384.more ++ units'.drop 4 ++
    ("driver.c", joint 3 (G.caller (dump 2) (Text.Mulx384.head 2) ++ shim (Seam.field "mulx384").run (G.runs.map fun i => (i, (dump 2).runOf i)) Text.Mulx384.free [Prep.paceOf 2 + 4] (among (dump 2) 2 3))) ::
    heads.map (fun h => (h.1, if h.1 == "public.h" then edits h.2 [(old, new)] else h.2)) ++ C.system) (10 + Text.Mulx384.more.length)
/-- On every fifth path; a text that is not read counts as passing, so that no fault is refused for that. -/
def judged (a n : ℕ) (old new : String) : Bool :=
  let P := edited a n old new
  let l := ((share (dump 2).consts a n 1 0).zipIdx.filter (·.2 % 5 == 0)).map (·.1)
  P.funcs.length < 9 || (claimSurvey le (keyed (lanes ++ [(shortAt U.length, 36, [shortLane params384.n])])) (pickTable inlined' U 0) (allJobs (T.length + parts'.length)) U.length (dump 2)
    (params384.gx, params384.gy) true l [(seeking a n, asserting P, a, n)]).1.size != 0

#control unchanged : (9 ≤ (edited 13 0 "drain();" "drain();").funcs.length && judged 12 32 "drain();" "drain();" && judged 13 0 "drain();" "drain();") = true
#control wrong_claims : ([
  ("  opposite(c, k2);\n  int outcome", "  int outcome"),
  ("if (outcome != UNKNOWN) return outcome;", "if (outcome != UNKNOWN) return 0;"),
  ("if (!is_zero(off)) return 3;", ""),
  ("if (!under(size, power)) return 3;", ""),
  ("opposite(c, k), opposite(c, g);", "opposite(c, k);"),
  ("odd(a) ? odd(b) ? 2 : 1 : odd(b) ? 0 : 3", "odd(a) ? odd(b) ? 2 : 0 : odd(b) ? 1 : 3"),
  ("set_bit(begun, columns + 1);", "set_bit(begun, columns);"),
  ("u1 = k2, u2 = k1, set_generator(c, m, T0);", "set_generator(c, m, T0);"),
  ("if (equal_to(c, e, m) != SAME) return 1;", "if (equal_to(c, e, m) == DIFFERENT) return 1;"),
  ("  set_point(c, m, T0, R);\n  if (equal_to", "  set_point(c, m, T0, A);\n  if (equal_to")].any fun x : String × String => judged 13 0 x.1 x.2) = false
#control wrong_signatures : ([
  ("even[67] = {2};", "even[67] = {3};"),
  ("memcpy(even + 1, signature, (size_t)c->size);", "memcpy(even + 1, signature + c->size, (size_t)c->size);"),
  ("half_size(c, e, m, point, R, k1, k2) == SAME", "half_size(c, e, m, point, R, k1, k2) != DIFFERENT"),
  ("half_size(c, e, m, point, R, k1, k2)", "half_size(c, e, m, point, R, k2, k1)"),
  ("== SAME) return 0;\n  return fastp_verify(storage, w, point, digest, length, signature);", "== SAME) return 0;\n  return 1;")].any fun x : String × String => judged 12 32 x.1 x.2) = false

end NistP.Small.Extra.Mulx384.Claims
