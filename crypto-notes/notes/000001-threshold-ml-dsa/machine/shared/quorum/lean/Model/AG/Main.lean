import Model.AG.Sims
import Model.AK.Main
import Model.AK.Bud
import Model.AX.Fair
import Model.AX.Cuts
import Model.AX.BoxMain
import Model.AX.Early
import Model.AR.Main
import Model.AL.Main
import Model.AM.Hop
import Model.AB.Main
import Model.AB.Bud
import Model.AW.Main
/-! All hops hold. -/
namespace E2E.AG
open E2E E2E.RO

theorem hopsU (K : Kem1) : HopsU K :=
  ⟨AX.hopFairA K, AX.hopCountA K, AX.hopCutsA K, AK.hopAlias K, AK.hopBudA K, AX.hopBoxX K, AX.hopEarlyX K, AR.hopNoCutA K⟩
theorem hopsL : HopsL (AB.engV AB.theX) simB := hopsL_of AL.hopAA AD.hopEV AL.hopSum AL.hopCA AB.hopBA AB.hopBB AW.hopWN AW.two
theorem hopsA (K : Kem1) : HopsA K (simP K) (AB.engV AB.theX) simB := ⟨storeA (hopsU K), AR.hopRefA K, AR.hopRefB K, hopsL⟩

end E2E.AG
