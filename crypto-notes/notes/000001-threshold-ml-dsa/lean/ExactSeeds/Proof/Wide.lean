import ExactSeeds.Proof.WideGap
import ExactSeeds.Proof.WideMix
import ExactSeeds.Proof.WideNear
import ExactSeeds.Proof.WideMean
/-! # The mean distance of the finer view -/
noncomputable section
namespace ExactSeeds.Proof
open Finset Common
open scoped BigOperators

/-- The distance is under an explicit Fourier sum for each matrix. -/
theorem Wide.near : Wide.Near := Wide.near_of (Wide.gap_of Wide.mixes)
/-- For gates of ten bits and at most twelve corrupt parties, the mean over a uniform matrix is at most `2^-220`. -/
theorem mean_wide_le {B : ℕ} (hB : B ≤ 13 * 1023) : 𝔼 A, wide B A ≤ 1 / 2 ^ 220 :=
  (expect_le_expect fun A _ => Wide.near B hB A).trans Wide.meanBound
theorem meanWide : MeanWide := fun _ hB => (mean_wide_le hB).trans (by norm_num)
end ExactSeeds.Proof
