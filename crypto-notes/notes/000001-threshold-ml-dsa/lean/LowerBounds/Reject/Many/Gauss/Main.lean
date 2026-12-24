import LowerBounds.Reject.Many.Gauss.Proof.Real
import LowerBounds.Reject.Many.Gauss.Proof.Integers
/-! # Many challenges for one nonce, with Gaussian nonce pieces: the theorems -/
namespace LowerBounds.Reject.Many.Gauss

/-- Under free inputs the Gaussian bound at the error `K ε` holds for `p / K`. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- With 256 challenges for each nonce a pass takes 45, 790 and 22,000 challenges at 9, 13 and 17 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

/-- Under checked inputs some single challenge passes at rate `p / K` and is key-free within `K ε`. -/
theorem oneChallengeChecked : OneChallengeChecked := oneChallengeChecked_holds

/-- Under checked inputs the bound for honest play at the error `K ε` holds for `p / K`. -/
theorem checkedBound : CheckedBound := checkedBound_holds

/-- When each nonce meets K challenges, the bound on the integers for discrete Gaussian key parts and pieces under
free inputs, at error K epsilon, holds for p/K. -/
theorem Integers.lowerBound : Integers.LowerBound := Integers.lowerBound_holds

/-- When each nonce meets K challenges, the bound on the integers under free inputs for discrete Gaussian pieces and
key parts that tilt well, such as those of ML-DSA-65, holds at error K epsilon for p/K. -/
theorem Integers.tiltBound : Integers.TiltBound := Integers.tiltBound_holds

end LowerBounds.Reject.Many.Gauss
