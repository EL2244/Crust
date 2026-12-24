import NistP.GoSmall.Asm.PairsStrips
import NistP.GoSmall.Asm.Runs.PairsSums384
import NistP.GoSmall.Asm.Runs.PairsMul384
import NistP.GoSmall.Asm.Runs.PairsMulBy384
import NistP.GoSmall.Asm.Pairs384.Lanes
import NistP.GoSmall.Asm.Runs.PairsSums521
import NistP.GoSmall.Asm.Runs.PairsMul521
import NistP.GoSmall.Asm.Runs.PairsMulBy521
import NistP.GoSmall.Asm.Pairs521.Lanes
/-! # Products, sums and copies in avx2_amd64.s -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace

variable {env : Env} (hl : Loaded env avx2)
include hl

/-- STATUS: mulPairs384, as Go linked it, does its task in constant time. -/
theorem mulPairs384_ok : Performs env avx2 "Lgo_mulpairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "mul" :=
  Pairs.product hl Runs.Pairs.mulBy384 Runs.Pairs.mul384 Pairs384.mul_lane
/-- STATUS: sumPairs384, as Go linked it, does its task in constant time. -/
theorem sumPairs384_ok : Performs env avx2 "Lgo_sumpairs384" { a64 := false } (pairs false) params384.p "sum" :=
  Pairs.sums hl Runs.Pairs.add384 Runs.Pairs.sub384 Pairs384.add_lane Pairs384.sub_lane
/-- STATUS: movePairs384, as Go linked it, does its task in constant time. -/
theorem movePairs384_ok : Performs env avx2 "Lgo_movepairs384" { a64 := false } (pairs false) params384.p "move" := Pairs.moves hl Runs.Pairs.spread384 Runs.Pairs.move384

/-- STATUS: mulPairs521, as Go linked it, does its task in constant time. -/
theorem mulPairs521_ok : Performs env avx2 "Lgo_mulpairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "mul" :=
  Pairs.product hl Runs.Pairs.mulBy521 Runs.Pairs.mul521 Pairs521.mul_lane
/-- STATUS: sumPairs521, as Go linked it, does its task in constant time. -/
theorem sumPairs521_ok : Performs env avx2 "Lgo_sumpairs521" { a64 := false } (pairs true) params521.p "sum" :=
  Pairs.sums hl Runs.Pairs.add521 Runs.Pairs.sub521 Pairs521.add_lane Pairs521.sub_lane
/-- STATUS: movePairs521, as Go linked it, does its task in constant time. -/
theorem movePairs521_ok : Performs env avx2 "Lgo_movepairs521" { a64 := false } (pairs true) params521.p "move" := Pairs.moves hl Runs.Pairs.spread521 Runs.Pairs.move521

end NistP.GoSmall.Asm
