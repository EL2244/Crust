import NistP.Small.Extra.Counts.Mulx384
/-! # Controls: faults in the text of fastp_decompress -/
namespace NistP.Small.Extra.Counts.Mulx384
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Seam.Mulx384 Text.Mulx384

/-- Whether the loop is the proved one and turn n passes after an edit of public.h, with code put before the body of sixteen; nothing if the text is unchanged or not read -/
def passes (n : ℕ) (old new : String) (known := known' (dump 2) (Text.Mulx384.head 2)) (before := Code.unset) : Option Bool :=
  let read (e : String → String) : Program := Across.spanned <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew7")
    (units'.take 4 ++ more ++ units'.drop 4 ++ heads.map (fun u => (u.1, e u.2)) ++ C.system) (9 + more.length)
  let P := read (·.replace old new)
  let P : Program := { P with funcs := P.funcs.map fun f : String × Func => if f.1 == "curve.c:sixteen" then (f.1, { f.2 with body := .seq before f.2.body }) else f }
  let Q := P.with "fastp_run_mulx384" (liftStand (dump 2) Text.Mulx384.free (some (8 * (workWords - 7))))
  if P.funcs.length < 9 || old != new && (read (·.replace old new)).funcs == (read id).funcs then none else
    some <| shapely Q extraWords known && (n == 0 || Text.passes (turnSurvey { hunt 0 0 with size := none } le (keyed (numbers ++ Seam.lanes D T.length)) (pickTable inlined (T ++ parts'.map some) 0) numberJobs (T.length + parts'.length) (dump 2) (turning Q known) known [n]))

/-- The text passes; another step, no clearing, a missing test against p, a repeated point, a short copy, another width, a write to the extra and a wrong stamp are refused. -/
#control faults : [passes 5 "i += 16" "i += 16", passes 0 "i += 16" "i += 15", passes 0 "memset(points, 0, 2 * size * count);" "",
    passes 5 "if (!under(SLOT_AT(m, T0), SLOT_AT(m, P))) return 1;" "", passes 5 "(i % n)" "(i / n)", passes 5 "2 * (size_t)(c->size * n))" "2 * (size_t)(c->size * n) - 1)",
    passes 5 "lanes ? 2 : 4" "lanes ? 2 : 6", passes 5 "i += 16" "i += 16" (before := .store 8 (Across.at' 1 64000) (.num 1)),
    passes 5 "i += 16" "i += 16" (known' (dump 2) ((Text.Mulx384.head 2).set stampAt 1))] = some true :: .replicate 8 (some false)

end NistP.Small.Extra.Counts.Mulx384
