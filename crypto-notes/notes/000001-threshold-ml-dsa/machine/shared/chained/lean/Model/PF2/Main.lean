import Model.PF2.Top
import Model.PF2.Lazy
import Model.PF2.ChalIx
import Model.PF2.Link
import Model.PF2.Count
import Model.PF2.Blk
import Model.PF2.Low
import Model.PF2.Asks
import Model.PF2.PoolMain
namespace E2E
open PF2

theorem hopG : StmtG ko2 := hopG_of «lazy» chalIx toPool good count blocks PF2.low Skel.hopPool
theorem ko2_asks : KoAsks ko2 := asks

end E2E
