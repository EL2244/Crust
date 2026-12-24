import SeedEngine.Specified.Proof.JoinWhole
import SeedEngine.Specified.Proof.JoinUse
import SeedEngine.Specified.Proof.RealClosed
import SeedEngine.Specified.Proof.Dealer
import SeedEngine.Setup.Main
/-! The claims from the set-up to the functionality, with no hypothesis left. -/
namespace SeedEngine.Specified.Proof

theorem onStep : OnStep := onStep_of realizesUnkeyed Keyed.eachKey
theorem whole : Whole := whole_of onStep byUse Setup.fromFresh dealtFresh
theorem wholeOracle : WholeOracle := wholeOracle_of realizesUnkeyed Setup.fromFresh dealtFresh

end SeedEngine.Specified.Proof
