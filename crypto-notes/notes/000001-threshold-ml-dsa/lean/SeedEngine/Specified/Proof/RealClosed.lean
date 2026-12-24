import SeedEngine.Specified.Proof.RealTop
import SeedEngine.Specified.Proof.IdealTop
import SeedEngine.Specified.Proof.ClockWatchIdeal
/-! The theorem for the engine as specified. -/
namespace SeedEngine.Specified.Proof

theorem fromPlain : FromPlain := fromPlain_of hopsStep watchIdeal clockLayer
theorem realizesUnkeyed : RealizesUnkeyed := realizesUnkeyed_from fromPlain
theorem realizes : Realizes := realizes_from fromPlain

end SeedEngine.Specified.Proof
