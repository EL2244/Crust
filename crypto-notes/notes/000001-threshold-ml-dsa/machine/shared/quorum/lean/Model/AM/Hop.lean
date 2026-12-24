import Model.AM.Top
import Model.AM.Lift
import Model.AM.ToV
namespace E2E.AD
open MM Skel

/-- **Hop E with adaptive corruption, on the vault.** -/
theorem hopEM' : AL.StmtEA (AB.engV moves) := liftEA _ fun nC α T => by
  have := PE.SysClose.trans' (hopEA nC) (PE.SysDom.close toV) α T
  rwa [Rat.add_zero] at this
theorem hopEV : AL.StmtEA (AB.engV AB.theX) := hopEM'

end E2E.AD
