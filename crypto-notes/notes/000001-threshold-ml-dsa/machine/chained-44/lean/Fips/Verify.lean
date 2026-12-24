import Fips.Expand
/-! Verify_internal of FIPS 204 at ML-DSA-44, on the oracles of the games. -/
namespace Threshold.Fips

/-- The result is none if a stream ran out. -/
def verify (pk M σ : Bytes) : Orc (Option Bool) :=
  OnLists.verify (hash .shake256) (hash .shake128) 256 pk M σ
end Threshold.Fips
