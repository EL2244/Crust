import Fips.Expand
/-! Verify_internal of FIPS 204 at ML-DSA-87, on the oracles of the games. -/
namespace Threshold.Fips

/-- The result is none if a stream ran out. The empty M' is refused; Algorithms 3 and 5 never form it. -/
def verify (pk M σ : Bytes) : Orc (Option Bool) :=
  if M = [] then .ret (some false) else OnLists.verify (hash .shake256) (hash .shake128) 384 pk M σ
end Threshold.Fips
