import NistP.GoSmall.Asm.PairsTurns
import NistP.GoSmall.Asm.Pairs384.Lanes
import NistP.GoSmall.Asm.Pairs384.Runs
import NistP.GoSmall.Asm.Pairs521.Lanes
import NistP.GoSmall.Asm.Pairs521.Runs
/-! # The loops of avx2_amd64.s -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86
variable {env : Env} (hl : Loaded env avx2)
include hl

/-- STATUS: doublePairs384, as Go linked it, does its task in constant time. -/
theorem doublePairs384_ok : Performs env avx2 "Lgo_doublepairs384" { a64 := false, guard := true, below := 24 } (Trace.pairs false) params384.p "double" :=
  Pairs.double_performs (big := false) (Hs := Pairs384.doubles) hl Pairs384.doubleframe rfl (fun
    | 0, _, rfl => Pairs384.doublerun0
    | 1, _, rfl => Pairs384.doublerun1
    | _ + 2, _, h => nomatch h) Pairs384.double_turn

/-- STATUS: stepPairs384, as Go linked it, does its task in constant time. -/
theorem stepPairs384_ok : Performs env avx2 "Lgo_steppairs384" { a64 := false, guard := true, below := 24 } (Trace.pairs false) params384.p "step" :=
  Pairs.step_performs (big := false) (Hs := Pairs384.steps) hl Pairs384.stepframe rfl (fun
    | 0, _, rfl => Pairs384.steprun0
    | 1, _, rfl => Pairs384.steprun1
    | 2, _, rfl => Pairs384.steprun2
    | 3, _, rfl => Pairs384.steprun3
    | 4, _, rfl => Pairs384.steprun4
    | 5, _, rfl => Pairs384.steprun5
    | 6, _, rfl => Pairs384.steprun6
    | 7, _, rfl => Pairs384.steprun7
    | 8, _, rfl => Pairs384.steprun8
    | 9, _, rfl => Pairs384.steprun9
    | _ + 10, _, h => nomatch h) Pairs384.step_turn

/-- STATUS: doublePairs521, as Go linked it, does its task in constant time. -/
theorem doublePairs521_ok : Performs env avx2 "Lgo_doublepairs521" { a64 := false, guard := true, below := 24 } (Trace.pairs true) params521.p "double" :=
  Pairs.double_performs (big := true) (Hs := Pairs521.doubles) hl Pairs521.doubleframe rfl (fun
    | 0, _, rfl => Pairs521.doublerun0
    | 1, _, rfl => Pairs521.doublerun1
    | _ + 2, _, h => nomatch h) Pairs521.double_turn

/-- STATUS: stepPairs521, as Go linked it, does its task in constant time. -/
theorem stepPairs521_ok : Performs env avx2 "Lgo_steppairs521" { a64 := false, guard := true, below := 24 } (Trace.pairs true) params521.p "step" :=
  Pairs.step_performs (big := true) (Hs := Pairs521.steps) hl Pairs521.stepframe rfl (fun
    | 0, _, rfl => Pairs521.steprun0
    | 1, _, rfl => Pairs521.steprun1
    | 2, _, rfl => Pairs521.steprun2
    | 3, _, rfl => Pairs521.steprun3
    | 4, _, rfl => Pairs521.steprun4
    | 5, _, rfl => Pairs521.steprun5
    | 6, _, rfl => Pairs521.steprun6
    | 7, _, rfl => Pairs521.steprun7
    | 8, _, rfl => Pairs521.steprun8
    | 9, _, rfl => Pairs521.steprun9
    | _ + 10, _, h => nomatch h) Pairs521.step_turn

end NistP.GoSmall.Asm
