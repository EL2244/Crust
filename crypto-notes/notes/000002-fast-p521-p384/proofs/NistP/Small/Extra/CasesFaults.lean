import NistP.Small.Extra.Text.Mulx384
import NistP.Small.Extra.Beyond
/-! # Faults in the test of the length that the check of sign8's refusal refuses -/
namespace NistP.Small.Extra.Mulx384
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text C384 Seam.Mulx384 Text.Mulx384
set_option maxRecDepth 100000

def zeroed (old new : String) : Bool :=
  let G := longForm (dump 2)
  let P := ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3") (units'.take 4 ++ more ++ units'.drop 4 ++
    ("driver.c", joint 3 (G.looseCaller (dump 2) (Text.Mulx384.head 2) ++ shim (Seam.field "mulx384").run [(9, (dump 2).run 9)] (169 :: Text.Mulx384.free) (Extra.paces 2))) ::
    heads.map (fun h => (h.1, if h.1 == "public.h" then edits h.2 [(old, new)] else h.2)) ++ C.system) (10 + more.length)
  P.funcs.length < 9 || runWays P rules [] G.entry [[[true]]] (fun _ => ()) (zeroing 96)

#control long_unchanged : zeroed "length > 65" "length > 65" = true
#control long_faults : ([("length > 65", "length == 66"), ("length > 65", "length > 66"), ("length > 65", "(uint32_t)length > 65"), ("length > 65", "(uint8_t)length > 65"),
  ("memset(signatures, 0, 16 * (size_t)c->size);", "memset(signatures, 0, 15 * (size_t)c->size);")].any fun x : String × String => zeroed x.1 x.2) = false

end NistP.Small.Extra.Mulx384
