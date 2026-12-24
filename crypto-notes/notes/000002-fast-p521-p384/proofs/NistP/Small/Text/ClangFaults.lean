import NistP.Small.Text.Mulx384Clang
import NistP.Small.Text.Survey
/-! # Controls: faults that only clang reads -/
namespace NistP.Small.Text.Mulx384.ClangFaults
open Isa NistP.Word Isa.Word NistP.Edge C384 Seam.Mulx384

/-- Whether function a passes with lines for clang before at; nothing if the text is unchanged or not read -/
def passesWith (a n : ℕ) (at' lines : String) : Option Bool :=
  let P := clang 2 3 a n (·.replace at' s!"#if defined(__clang__) && defined(FASTP_X86)\n{lines}\n#endif\n{at'}")
  if P.funcs.length ≤ 1 || P.funcs == (clang 2 3 a n).funcs then none else some <| overPasses P (dump 2) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) formatMulx384.le a n
def sign := "  return run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);"
def other := "  if (k->stamp != c->stamp) return refuse(c, shared);"

/-- bytes of k in the signature after a clear, k as the signature without a run and d in the output of a refusal are refused; a test of the place of the output is not read; a harmless change passes. -/
#control refused_clang : (passesWith 2 48 sign "  uint8_t x = k[0];\n  int r = run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);\n  clear(c, m);\n  signature[0] = x;\n  return r;" == some false &&
    passesWith 2 48 sign "  if (w->opaque[8400] == 7) { memcpy(signature, k, 48); return 0; }" == some false &&
    passesWith 5 0 other "  if (k->stamp != c->stamp) { memcpy(shared, d, 48); return 1; }" == some false &&
    (clang 2 3 5 0 (·.replace other ("#ifdef __clang__\n  if (shared == d) w->opaque[8400] = d[0];\n#endif\n" ++ other))).funcs.length ≤ 1 &&
    passesWith 5 0 other "  if (k->stamp != c->stamp) { memset(shared, 0, 48); return 1; }" == some true) = true

end NistP.Small.Text.Mulx384.ClangFaults
