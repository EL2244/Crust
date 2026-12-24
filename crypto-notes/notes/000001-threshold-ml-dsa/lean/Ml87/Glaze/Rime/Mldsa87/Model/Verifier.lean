import Ml87.Common.Dist
import Ml87.Common.MLDSA
-- A copy of `Rime.Mldsa87.Model.Verifier`, cut to what is used here, with no constant changed.
/-! # Matrices and stacked vectors of ML-DSA-87, under Rime's names

The verifier of the source is not copied, since the claims use that of `Ml87.Common.MLDSA`. They read `Pair` alone, as the type of the sampler's output, and the rest
serves proofs. -/
open Common
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function
/-- The matrix A: eight rows of seven polynomials, in coefficient form. -/
abbrev Mat := Fin 8 → Fin 7 → Fin 256 → Fq
/-- A stacked vector over the integers, with seven polynomials in its first part and eight in its second: a piece, a share
or a nonce. -/
abbrev Pair := Vec 7 ℤ × Vec 8 ℤ
/-- The product A v in the ring. -/
def Mat.app (A : Mat) (v : Vec 7 Fq) : Vec 8 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- The image A x + x' mod q of a stacked vector (x, x'). -/
def image (A : Mat) (s : Pair) : Vec 8 Fq := A.app (modq s.1) + modq s.2
end Rime.Mldsa87
