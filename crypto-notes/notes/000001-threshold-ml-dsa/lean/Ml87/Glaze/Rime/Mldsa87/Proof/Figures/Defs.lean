import Ml87.Glaze.Rime.Mldsa87.Model.Functions
import Ml87.Glaze.Rime.Proof.Figures.Defs
-- A copy of `Rime.Mldsa87.Proof.Figures.Defs`, cut to what is used here, with no constant changed.
/-! # Rime at ML-DSA-87: the laws behind the lattice terms -/
open Common Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87
open Classical Finset
open scoped ENNReal
/-- The law of the sampler's output on uniform bytes, given that the draw succeeds. v₁ and v₂ are the variances of the two
parts, as fractions. -/
def sampLaw (v₁ v₂ : ℕ × ℕ) : PMF Pair := (given ((unif Strings).map (gaussianSample v₁ v₂)) (·.isSome)).map (·.getD 0)
namespace Constants
export Rime.Constants (moment chance)
/-- The widths s₁ and s₂ smooth the kernel lattice of [A | I]: the sum of exp(-2 π² Σ s² ξ²) over the nonzero points ξ of
its dual is at most ε. -/
def Smooth (s₁ s₂ ε : ℝ) (A : Mat) : Prop := GaussianHints.Good (Ring.Abar (k := 8) (l := 7) A) (Ring.blk 8 7 s₁ s₂) ε
/-- A is smooth at the widths √32 · 941 and 941, with ε = 2^-110. -/
def Good (A : Mat) : Prop := Smooth (√32 * 941) 941 (2 ^ (-110 : ℤ)) A
end Constants
end Rime.Mldsa87
