import SeedEngine.Specified.Proof.Hops
import SeedEngine.Specified.Proof.RealJoin
import SeedEngine.Specified.Proof.RealSalts
import SeedEngine.Specified.Proof.RealStrings
import SeedEngine.Specified.Proof.RealFit
import SeedEngine.Specified.Proof.RealCounts
import SeedEngine.Specified.Proof.RealCountsLayer
import SeedEngine.Specified.Proof.ClockCounts
import SeedEngine.Specified.Proof.ClockLayer
import SeedEngine.Specified.Proof.ClockValues
import SeedEngine.Specified.Proof.ClockWatchReal
/-! The real world lies near the plain engine, and the theorem follows from the like step for the ideal world. -/
namespace SeedEngine.Specified.Proof

theorem toPlain : ToPlain :=
  toPlain_of realSalts realStrings realFit hopsHidden hopsEnds hopsStep clockValues watchReal clockLayer clockCounts
theorem realizesUnkeyed_from (h : FromPlain) : RealizesUnkeyed := realizesUnkeyed_of toPlain h layerKeeps
theorem realizes_from (h : FromPlain) : Realizes := realizes_of (realizesUnkeyed_from h)

end SeedEngine.Specified.Proof
