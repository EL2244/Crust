import Common.MLDSA
import Glaze.Samples.Statement

/-!
# No short image

The anchor is a list of public samples of a key, on a uniform matrix. This file holds Lemma N1 of proofs/glaze-lasting-anchor.md: such a matrix
has no nonzero vector whose image is short. The claim is statistical, and it asks nothing of module-SIS.

What the model takes and leaves.
* The ring is `ℤ_Q[X]/(X^256 + 1)` for the prime `Q = 2^132 - 10239`, on coefficients, with the product `ringMul` of ML-DSA.
* The vector `ξ` may have any length. Only its image is asked to be short.
* The matrix is one uniform draw. The step from the stream of a hash to uniform residues is outside, and so is the factor for
  the number of matrices that hash calls read, classical or quantum.
* Not in Lean: Lemmas N2, N3 and N8, Theorem N5 and the corollaries, which use this lemma, and any game of sessions.
-/

noncomputable section

namespace Glaze.Anchor

open Common Finset
open Glaze.Lasting (chance)
open Glaze.Samples (Q)

instance : NeZero Q := ⟨by norm_num⟩

variable {m k : ℕ}

/-- A matrix with `m` rows and `k` columns of ring elements: row, column, coefficient. -/
abbrev Rows (m k : ℕ) : Type := Fin m → Fin k → Fin 256 → ZMod Q

/-- The product `A ξ`. -/
def app (A : Rows m k) (ξ : Vec k (ZMod Q)) : Vec m (ZMod Q) := fun c => ∑ j, ringMul (A c.divNat j) ξ j c.modNat

/-- The Euclidean length of the centred vector. -/
def length (v : Vec m (ZMod Q)) : ℝ := √(∑ i, ((v i).valMinAbs : ℝ) ^ 2)

/-- Some nonzero vector has a centred image of length at most `B`. -/
def ShortImage (m k : ℕ) (B : ℝ) (A : Rows m k) : Prop := ∃ ξ ≠ 0, length (app A ξ) ≤ B

/-- The bound `X₀` of the lasting pool in the late form at degree 256. -/
def X₀ : ℝ := 113 * 2 ^ 62

/-- The bound `ē` on the noise of an anchor of `m` samples: `ē² = (6/5) (256 m) 4.2²`. -/
def noise (m : ℕ) : ℝ := √(6 / 5 * (256 * m) * 4.2 ^ 2)

/-- **Lemma N1.** For a uniform matrix of 69 rows and 32 columns, a nonzero vector with an image of length at most
`12 X₀ + 108 ē` exists with chance at most `2^-4800`. -/
def ImageClaim : Prop := chance (ShortImage 69 32 (12 * X₀ + 108 * noise 69)) ≤ 2 ^ (-4800 : ℝ)

/-- The pairs `(X / 2^62, d_max)` of the pool and of the classes A, B, C, A′, B′, C′ and W of the levers. -/
def classes : List (ℕ × ℕ) := [(113, 6), (214, 6), (580, 4), (900, 3), (207, 6), (560, 4), (876, 3), (133, 6)]

/-- **The lemma at the other bounds.** For each pair put `B = 6 X + d_max (X₀ + 18 ē)`, as Corollary N7 does. At 69 rows and 32
columns the chance stays at most `2^-4800`, and the first pair gives `ImageClaim` again. At 75 rows and 35 columns it is at most
`2^-2900`. -/
def ClassesClaim : Prop :=
  ∀ c ∈ classes, chance (ShortImage 69 32 (6 * (c.1 * 2 ^ 62) + c.2 * (X₀ + 18 * noise 69))) ≤ 2 ^ (-4800 : ℝ) ∧
    chance (ShortImage 75 35 (6 * (c.1 * 2 ^ 62) + c.2 * (X₀ + 18 * noise 75))) ≤ 2 ^ (-2900 : ℝ)

end Glaze.Anchor

end
