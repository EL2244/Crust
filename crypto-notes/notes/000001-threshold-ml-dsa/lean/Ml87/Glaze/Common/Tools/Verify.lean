import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Challenge
import Ml87.Glaze.Common.Tools.Encoding
-- A copy of a part of `Common.Tools.Verify` at the constants of ML-DSA-87.
/-! # What the verifier computes, and the size of `c t₀` -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q : Type} {R : Q → Type}

/-- `A z - c 2^d t₁ = (A z - c t) + c t₀`. -/
theorem verifier_point (A : Mat) (t : Vec 8 Fq) (c : Fin 256 → ℤ) (z : Vec 7 Fq) :
    A.app z - scale c (scaleUp (high t)) = A.app z - scale c t + scale c (modq (low t)) := by
  rw [← sub_scaleUp_high, scale_sub]; abel
theorem size_challenge_low (o : Out) (t : Vec 8 Fq) : size (centred (scale (sampleInBall o) (modq (low t)))) ≤ 245760 :=
  size_scale_challenge o (η := 4096) ((size_centred_modq _).trans (size_low_le t))
end Common
