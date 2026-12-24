import LowerBounds.Bytes.Leak.Proof
import LowerBounds.Bytes.Exact.Proof.Bound
/-! # A short response with no rejection leaks: the theorems -/
namespace LowerBounds.Bytes.Leak.Main
theorem responseEntropy : ResponseEntropy := Leak.responseEntropy
theorem oneChallenge : OneChallenge := Leak.oneChallenge
theorem freshChallenges : FreshChallenges := Leak.freshChallenges
theorem atMldsa : AtMldsa := fun c times χ μ Ω ν hc h =>
  Leak.oneChallenge _ _ times χ μ Ω ν fun u v e => Exact.scale_injective hc ((h u).symm.trans (e.trans (h v)))
end LowerBounds.Bytes.Leak.Main
