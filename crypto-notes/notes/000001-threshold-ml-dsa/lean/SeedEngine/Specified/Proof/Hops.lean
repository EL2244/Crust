import SeedEngine.Specified.Proof.HopsJoin
import SeedEngine.Specified.Proof.HopsBook
import SeedEngine.Specified.Proof.HopsHidden
import SeedEngine.Specified.Proof.HopsPages
import SeedEngine.Specified.Proof.HopsKnown
import SeedEngine.Specified.Proof.HopsTuples
import SeedEngine.Specified.Proof.HopsEnds
/-! The step between the two worlds of code in query form. -/
namespace SeedEngine.Specified.Proof

theorem hopsHidden : HopsHidden := hopsHidden_of hopsBook
theorem hopsPages : HopsPages := hopsPages_of hopsBook
theorem hopsStep : HopsStep := hopsStep_of hopsEnds hopsPages hopsKnown hopsTuples

end SeedEngine.Specified.Proof
