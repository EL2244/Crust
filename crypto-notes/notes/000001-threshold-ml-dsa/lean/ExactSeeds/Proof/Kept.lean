import ExactSeeds.Proof.KeptGiven
import ExactSeeds.Proof.KeptFourier
import ExactSeeds.Proof.KeptReach
import ExactSeeds.Proof.KeptVanish
import ExactSeeds.Proof.KeptFew
import ExactSeeds.Proof.KeptJoin
/-! # The mean distance for kept polynomials -/
noncomputable section
namespace ExactSeeds.Proof
open Finset Common
open scoped BigOperators

/-- The mean of the distance over a uniform matrix is at most `2^-198`. -/
theorem meanKeptSharp : 𝔼 A, kept A ≤ 1 / 2 ^ 198 :=
  Kept.sharp_of Kept.given (Kept.fourier_of Kept.cells) Kept.reach Kept.vanish Kept.fewMean Kept.manyMean

theorem meanKept : MeanKept := meanKeptSharp.trans (by norm_num)

end ExactSeeds.Proof
