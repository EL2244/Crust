import Model.PF2.Top
import Model.PW.Main
import Model.PW.PoolTA
import Model.PF2.Count
import Model.PF2.Blk
import Model.PF2.Low
import Model.PF2.Asks
import Model.PF2.PoolMain
namespace E2E
open PF2

theorem hopG : StmtG koH := hopG_of PW.front PW.mid PW.bud PW.rows good count blocks PF2.low (Skel.poolT Skel.hopPool) Skel.hopPool
theorem koH_asks : KoAsks koH := fun H n _ a b ha hb =>
  asks H n _ a b (fun E => (two_bud PW.bud E (ha E) (hb E)).1) fun E => (two_bud PW.bud E (ha E) (hb E)).2

end E2E
