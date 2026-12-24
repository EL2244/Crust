import Moulin.Proof.Rejection.Game
import Moulin.Proof.Rejection.Moments
/-! # The rejection theorem -/
namespace Moulin
theorem rejection : Rejection.Claim := Rejection.Bridge.claim
theorem nonce_moments : Rejection.Moments := Rejection.Bridge.moments
end Moulin
