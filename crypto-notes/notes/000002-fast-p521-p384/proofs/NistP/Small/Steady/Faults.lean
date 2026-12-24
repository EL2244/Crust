import NistP.Small.Clang.Mulx384
import NistP.Small.Rust.Mulx384
import NistP.Small.Rust.AnyWatch
import NistP.Small.Steady.TextMulx384
/-! # Controls: faults for one value of cpu, one length or one place, which the lists of cases let pass -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Rust

/-- Before at, a byte of the digest is compared if the word x is y at the bits of mask. -/
def only (t at' digest x : String) (mask y : ℕ) : String :=
  t.replace at' s!"{x}  %g1 = and i64 %g0, {mask}\n  %g2 = icmp eq i64 %g1, {y}\n  %g3 = load i8, ptr {digest}, align 1\n  %g4 = select i1 %g2, i8 %g3, i8 0\n  %g5 = icmp eq i8 %g4, 5\n{at'}"
def word (p : String) (i : ℕ) := s!"  %g = getelementptr inbounds i64, ptr {p}, i64 {i}\n  %g0 = load i64, ptr %g, align 8\n"
def inMulx := inC "mulx384" Text.Mulx384.dump []
def old (t : String) : Bool := t != Clang.x86 && passes inMulx 2 2 64 .kept (c C384.heads Text.Mulx384.head t inMulx 2 2 64 .kept)
def new (t : String) (k := 4) : Bool := let P := anyC C384.heads (Text.Mulx384.head 2) t inMulx 2 k 2 72 .kept; Step.accepts P (anyLook inMulx 2 2 72 .kept P)
def inDigest := "  %cmp = icmp ult i64 %length, %conv\n"
def placed := only Clang.x86 "  call void @digest_of(ptr noundef %call, " "%digest" "  %g0 = ptrtoint ptr %w to i64\n" 63 48

/-- clang's IR: under bit 20 of cpu, for 17 bytes, and at one place. -/
#control any_c : (new Clang.x86 && [only Clang.x86 inDigest "%digest" (word "%c" 109) 1048576 1048576, only Clang.x86 inDigest "%digest" "  %g0 = add i64 %length, 0\n" 255 17].all (fun t => old t && !new t) &&
  old placed && new placed && !new placed 6) = true

def inCrate := "  %_16 = shl i64 %_0.i.sroa.0.0, 8\n"
def both (t : String) : List Bool := let (P, Q) := (anyRust Rust.mulx384 4098 2 72 .kept 4 t, anyTime Rust.mulx384 4098 2 72 4 t)
  [passes Rust.mulx384 4098 2 64 .kept (rust Rust.mulx384 4098 2 64 .kept t), Step.accepts P (anyLook Rust.mulx384 4098 2 72 .kept P), Step.accepts Q (anyTimed Rust.mulx384 4098 2 72 Q)]
/-- The crate: under bit 20 of cpu, and for 17 bytes. -/
#control any_crate : (both Rust.x86 == [true, true, true] && [only Rust.x86 inCrate "%digest.0" (word "%m" 109) 1048576 1048576, only Rust.x86 inCrate "%digest.0" "  %g0 = add i64 %digest.1, 0\n" 255 17].all (both · == [true, false, false])) = true

end NistP.Small.Watch

namespace NistP.Small.Text.Mulx384
open Isa NistP.Edge C384 Seam.Mulx384
def signs := "  digest_of(c, m, digest, length);\n  if (routine(c, BASE))"
/-- The program with lines before the digest is read in sign, under the driver d -/
def with' (lines d : String) (skew : ℕ) (one := false) : Program := C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew{skew}")
  ((units'.take 4 ++ more ++ units'.drop 4).map (fun u => (u.1, (if one then ["field384", "field521", "mulx521", "ifma384", "ifma521", "avx2384", "avx2521", "neon384", "neon521", "sve384", "sve521", "words384", "narrow384", "narrow521"] else []).foldl (fun s f => s.replace s!"&fastp_{f}," "&fastp_mulx384,") (u.2.replace signs (lines ++ signs)))) ++ ("driver.c", d) :: heads ++ C.system) (10 + more.length)
def leaves (lines : String) (short : Bool) : Bool :=
  let P := named "fastp_run_mulx384" (with' lines (leftCaller D (head 2) 2 65571 2 3 short ++ anyShim D (runsFor D 2 48) free 2 short) 3)
  P.funcs.length < 9 || runWays P rules ((unread numberJobs).map (·.sum) ++ outsides D 48 (T.length + parts'.length)) (leftEntry D 2 48) (leftAfter D 2 short) (fanAfter 2 short) (fansAfter D 2 short fun j => 3 ≤ j && j < 3 + memoryWords)
def shows (lines : String) : Bool :=
  let P := with' lines (anyTimed 48 (head 2) (.replicate peerTables 0 ++ [(head 2).getD stampAt 0]) ++ "int fastp_machine(uint64_t *m, const uint8_t *in0, const uint8_t *in1, uint8_t *out);
int fastp_run_mulx384(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) { return fastp_machine(m, in0, in1, out); }\n") 2 true
  P.funcs.length < 9 || quietBy (anyPlan P ["fastp_machine"] ([0, 2, 5].map fun a => ((timing a).name, []))) P ["fastp_machine"] ([0, 2, 5].map fun a => ((timing a).name, [])) []
/-- As text: a byte of d in the work area, or a branch on it, under bit 20 of cpu and for one short or long length. -/
#control any_text : (leaves "" true && leaves "" false && !leaves "  w->opaque[8400] = d[0] & -(c->constants[CPU] >> 20 & 1);\n" false && !leaves "  w->opaque[8400] = d[0] & -(length >> 4 & 1);\n" true &&
  !leaves "  w->opaque[8400] = d[0] & -(length >> 40 & 1);\n" false && shows "" && !shows "  if (c->constants[CPU] >> 20 & 1 && d[0]) drain();\n" && !shows "  if (length == 17 && d[0]) drain();\n") = true
end NistP.Small.Text.Mulx384
