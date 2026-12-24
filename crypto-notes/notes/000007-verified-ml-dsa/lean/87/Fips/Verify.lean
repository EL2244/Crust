import Fips.Expand
import Fips.Parts
import Fips.Set
/-! Verify_internal of FIPS 204 for ML-DSA-87. -/
namespace MlDsa.Fips

/-- Algorithm 8, after the tests of length of section 3.6.2. The result is none if a stream ran out.
The empty M' is refused; Algorithms 3 and 5 never form it. -/
def verify (pk M σ : Bytes) : Orc (Option Bool) :=
  if M = [] then pure (some false) else OnLists.verify (hash .shake256) (hash .shake128) 384 pk M σ
end MlDsa.Fips
