import Adaptive.Proof.ZeroSum
import Adaptive.Proof.LateOffset
import Adaptive.Proof.Partition
import Adaptive.Proof.Survivor
import Adaptive.Proof.Pool
import Adaptive.Proof.Refresh
import Adaptive.Proof.Virtual
import Adaptive.Proof.Cells
import Adaptive.Proof.Session
import Adaptive.Proof.Masked
import Adaptive.Proof.Dealt

namespace Adaptive

theorem views : ViewsClaim := fun _ _ _ _ _ _ sys sys' Good hc h env n W hW =>
  chance_eq sys sys' Good hc h env n W hW

theorem pool : Pool.Claim := Pool.claim

theorem virtual_party : Virtual.Claim := Virtual.claim

theorem virtual_calls : Virtual.CallsClaim := Virtual.callsClaim

theorem cells : Cells.Claim := Cells.claim

theorem zero_sum : ZeroSum.Claim := ZeroSum.claim

theorem offset_anywhere : ZeroSum.OffsetClaim := ZeroSum.offsetClaim

theorem offset_late : ZeroSum.LateOffsetClaim := ZeroSum.lateOffsetClaim

theorem partition_steps : PartitionClaim := partition

theorem late_test : LateTestClaim := lateTest

theorem one_survivor : Survivor.Claim := Survivor.claim

theorem refresh_mean_square : Refresh.MeanSquare := Refresh.meanSquare

theorem refresh_range : Refresh.Range := Refresh.range

theorem refresh_ten_pieces : Refresh.TenPieces := Refresh.tenPieces

theorem sessions : Session.Claim := Session.claim

theorem masked_sessions : Masked.Claim := Masked.claim

theorem masked_at_closure : Masked.AtClosure := Masked.atClosure

theorem openings : Openings.Claim := Openings.claim

theorem dealt : Dealt.Claim := Dealt.claim

end Adaptive
