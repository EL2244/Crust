import NistP.Small.Extra.Plainer.Room384
/-! # Controls: the checks over the portable machine refuse groups and turns with a fault -/
namespace NistP.Small.Extra.PlainerFaults
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Plain384

def faulty (f : String × String × String) (driver : String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 skew0 optimised !__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack)")
    (((units' ++ ("driver.c", driver) :: heads).map fun u => if u.1 == f.1 then (u.1, u.2.replace f.2.1 f.2.2) else u) ++ C.system) 10
def lanes := (List.range T.length).map (fun i => (i, width T i, ms.getD i [])) ++ more
def grouping (f : String × String × String) : Bool :=
  let P := faulty f (groupCaller portable384 image.head! (.own 2))
  unitsOk P T jobs.2 && Text.passes (groupSurvey seeking le (keyed (lanes ++ further)) (pickTable inlined' (T ++ added.map some) 0) chosen portable384 P (.own 2) P384.gx P384.gy)
def turns (f : String × String × String) : Bool :=
  let l := known' portable384 image.head!
  Text.passes (turnPlainSurvey (hunt 0 0) le (keyed lanes) (pickTable inlined T 0) jobs.2 portable384 (turning (faulty f "") l) l 5)
def refused (passes : String × String × String → Bool) (f : String × String × String) : Bool :=
  !(faulty f "").funcs.isEmpty && (faulty f "").funcs != (faulty ("", "a", "a") "").funcs && !passes f

/-- the texts as they are pass. -/
#control passing : (grouping ("", "a", "a") && turns ("", "a", "a")) = true

/-- one random string for all claims, y left out of the test of keys, another table, no test of off, a row not added, pick without the sign. -/
#control groups : [("public.h", "i < count ? random + 16 * i : zeros", "i < count ? random : zeros"), ("public.h", " | (a[1][i] ^ SLOT_AT(m, T1)[i])", ""),
    ("public.h", "r->tables + i * ENTRIES * field_of(c)->entry", "r->tables"), ("public.h", "if (!is_zero(SLOT_AT(m, T0))) return DIFFERENT;\n  if (is_zero(SLOT_AT(m, T1)))", "if (is_zero(SLOT_AT(m, T1)))"),
    ("public.h", "if (i) run_extra(c, from, ROW", "if (i > 1) run_extra(c, from, ROW"), ("words.h", "flip(memory + FIELD_AT + LIMBS * (n.at + i), digit(memory, first + i));", "")].all (refused grouping) = true

/-- a lot that begins too late, a byte behind the output, x not tested. -/
#control turnsRefused : [("public.h", "compressed + (size + 1) * i, (int)n", "compressed + size * i, (int)n"), ("public.h", "2 * (size_t)(c->size * n)", "2 * (size_t)(c->size * n) + 1"),
    ("public.h", "if (!under(SLOT_AT(m, T0), SLOT_AT(m, P))) return 1;\n    memcpy(in", "memcpy(in")].all (refused turns) = true

end NistP.Small.Extra.PlainerFaults
