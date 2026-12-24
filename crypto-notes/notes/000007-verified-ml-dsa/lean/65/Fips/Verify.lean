import Fips.Expand
import Fips.Parts
import Fips.Set
/-! Verify_internal of FIPS 204 for ML-DSA-65. -/
namespace MlDsa.Fips

/-- Algorithm 8, after the tests of length of section 3.6.2. The result is none if a stream ran out. -/
def verify (pk M σ : Bytes) : Orc (Option Bool) :=
  OnLists.verify (hash .shake256) (hash .shake128) 256 pk M σ
end MlDsa.Fips
