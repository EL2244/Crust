import NistP.Small.Extra.Plain.Laws384
/-! # Controls: the checks over the portable machine refuse further calls with a fault -/
namespace NistP.Small.Extra.PlainFaults
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Plain384

def faulty (file a b driver : String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 skew0 optimised !__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack)")
    (((units' ++ ("driver.c", driver) :: heads).map fun f => if f.1 == file then (f.1, f.2.replace a b) else f) ++ C.system) 10
/-- Call a (14: decompress) with length or count n -/
def passes (a n : ℕ) (f : String × String × String) : Bool :=
  let D := at' (if a = 9 then n else 0)
  let G := if a = 14 then unpacking D n else form D a n
  let P := faulty f.1 f.2.1 f.2.2 (G.caller D image.head!)
  let means := keyed ((List.range T.length).map (fun i => (i, width T i, ms.getD i [])) ++ more)
  unitsOk P T jobs.2 && Text.passes (plainSurvey (hunting D.stride (if a = 7 then 3 else 0)) le means (pickTable inlined T 0) jobs.2 D
    [(P, G, if a = 14 then decompressing (D.consts true) n (lotsOf D n) else trees (D.consts true) a n, if a = 14 then packedGiven D n else given D a n, a != 7, if a = 14 then [] else secrets a)] [])
def refused (a n : ℕ) (f : String × String × String) : Bool :=
  let P (f : String × String × String) := faulty f.1 f.2.1 f.2.2 ""
  !(P f).funcs.isEmpty && (P f).funcs != (P ("", "a", "a")).funcs && !passes a n f

/-- the texts as they are pass. -/
#control passing : [(14, 6), (7, 0), (6, 0), (9, 32)].all (fun (a, n) => passes a n ("", "a", "a")) = true

/-- x not tested, the tag not copied, another point repeated, b left out, a point too few, no zeros after a failure, a lot that begins too late. -/
#control unpacking : [("if (!under(SLOT_AT(m, T0), SLOT_AT(m, P))) return 1;\n    memcpy(in", "memcpy(in"), ("memcpy(in + pitch(c) * i, from, (size_t)c->size + 1)", "memcpy(in + pitch(c) * i + 1, from + 1, (size_t)c->size)"),
    ("(c->size + 1) * (i % n)", "(c->size + 1) * (i % n / 2)"), ("memcpy(SLOT_AT(m, T3), c->b, 72);\n  if (which", "if (which"), ("2 * (size_t)(c->size * n)", "2 * (size_t)(c->size * n) - 1"),
    ("memset(points, 0, 2 * size * count);\n      return 1;", "return 1;"), ("compressed + (size + 1) * i, (int)n", "compressed + size * i, (int)n")].all (fun x => refused 14 6 ("public.h", x.1, x.2)) = true

/-- CHECK with its numbers exchanged, REDUCE that keeps or that drops, LOAD without its offset. -/
#control units : [("words.h", "fastp_check(ok, w + a, w + b)", "fastp_check(ok, w + b, w + a)"), ("modulus.c", "(t[i] ^ x[i]) & keep", "(t[i] ^ x[i]) & ~keep"), ("modulus.c", "& (or | -or) >> 63", ""),
    ("words.h", "(a ? in1 : in0) + b", "(a ? in1 : in0)")].all (refused 14 1) = true

/-- digests at the wrong distance, d and k exchanged, a point that is not tested. -/
#control secrets' : (refused 9 32 ("public.h", "(uint64_t)length * (uint64_t)i << 48", "(uint64_t)n * (uint64_t)(i / 2) << 48") && refused 9 32 ("public.h", "c->base[SECRET], d, k, signatures", "c->base[SECRET], k, d, signatures") &&
    refused 7 0 ("public.h", "if (enter(c, m, 0, 0)) return 1;\n  return 0;", "enter(c, m, 0, 0);\n  return 0;")) = true

end NistP.Small.Extra.PlainFaults
