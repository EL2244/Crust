import NistP.Small.Extra.Text.Mulx384
import NistP.Small.Extra.AnyCount
/-! # Faults in the test of the count that the check refuses -/
namespace NistP.Small.Extra.Mulx384
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text C384 Seam.Mulx384 Text.Mulx384
set_option maxRecDepth 100000

def counted (a : ℕ) (old new : String) : Bool :=
  let G := countForm (dump 2) a
  let P := ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3") (units'.take 4 ++ more ++ units'.drop 4 ++
    ("driver.c", joint 3 (G.looseCaller (dump 2) (Text.Mulx384.head 2) ++ shim (Seam.field "mulx384").run [(9, (dump 2).run 9)] (169 :: Text.Mulx384.free) (Extra.paces 2))) ::
    heads.map (fun h => (h.1, if h.1 == "public.h" then edits h.2 [(old, new)] else h.2)) ++ C.system) (10 + more.length)
  P.funcs.length < 9 || runWays (cutting P) rules [] (G.entry true) [[[true, true, true]]] (fun _ => ()) (counting G.outAt (cellsOf G.bytes + workWords))

#control counts_unchanged : [10, 11].all (counted · "count < 2" "count < 2") = true
#control counts_faults : ([("count < 2", "count < 1"), ("6 % count", "12 % count"), ("count < 2 || 6 % count", "count < 2"), ("6 % count) return 1", "6 % count) return 0"), ("6 % count", "6 % (count & 255)"),
  ("  if (!c || count < 2", "  memset(w, 0, 8);\n  if (!c || count < 2")].any fun x : String × String => [10, 11].any (counted · x.1 x.2)) = false

end NistP.Small.Extra.Mulx384
