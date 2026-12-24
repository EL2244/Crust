import Ml87.Glaze.Pingo.Scores.Proof.TwistSpec
import Common.Threshold
import Ml87.Glaze.Common.Hardness
import Common.Oracle
import Ml87.Common.Dist
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Pingo.Folding.Prime
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Glaze.Statement.KeyCheck
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.JointTest.Statement.Steer
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.Attempt
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.JointTest.Statement.Core
import Ml87.Glaze.JointTest.Statement.Redraw
import Ml87.Glaze.Rime.Model.Functions
import Ml87.Glaze.Pingo.Scores.Proof.CheatersSpec
import Ml87.Glaze.Pingo.Scores.Proof.Cheaters
import Ml87.Glaze.JointTest.Proof.Looks
import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.JointTest.Proof.SteerFit
import Ml87.Glaze.Common.Tools.RingConj
import Ml87.Glaze.Pingo.Squares.Proof.Rotation
import Ml87.Glaze.Pingo.Squares.Proof.Sizes
import Ml87.Glaze.Pingo.Squares.Proof.Tail
import Ml87.Glaze.Steps.Proof.Spectrum
import Ml87.Glaze.Pingo.Squares.Proof.Walk
import Pingo.Squares.Proof.Short
import Pingo.Squares.Proof.Long0
import Pingo.Squares.Proof.Long1
import Pingo.Squares.Proof.Long2
import Pingo.Squares.Proof.Long3
import Pingo.Squares.Proof.Long4
import Pingo.Squares.Proof.Long5
import Ml87.Glaze.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Ml87.Glaze.Pingo.Squares.Proof.Roots
import Ml87.Glaze.Rime.Proof.Figures.Samp
import Ml87.Glaze.Common.Tools.Challenge
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Rime.Proof.Lemmas.CommitReveal.GESib
import Ml87.Glaze.Rime.Proof.Lemmas.Sampler.Hop
import Rime.Proof.Lemmas.Sampler.Mask
import Shared.Join.Count.Map
import Ml87.Glaze.Rime.Proof.Functions
import Rime.Proof.Lemmas.Sampler.AccRows
import Rime.Proof.Lemmas.Sampler.JointVec
import Rime.Proof.Lemmas.Sampler.WAllMain
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Samp
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Spec
-- A copy of a part of `Pingo.Scores.Proof.Fixed.Sharp` at the constants of ML-DSA-87.
/-! # The price of the sampler at the variances of the rows -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset Classical Real JointTest JointTest.Proof Pingo.Coin
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants
open scoped ENNReal
set_option exponentiation.threshold 300

open Rime.Mldsa87.Constants (voidCap sampLaw_le some_le void_pow) in
theorem moment_at {v₁ v₂ : ℕ × ℕ} {e₁ e₂ d : ℝ} (hM : Rime.Mldsa87.Samp.strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 7616) (p₁ : 0 < (v₁.1 : ℝ) / v₁.2)
    (p₂ : 0 < (v₂.1 : ℝ) / v₂.2) (h₁ : SampClose v₁.1 v₁.2 (16384 : ℕ) e₁ d) (h₂ : SampClose v₂.1 v₂.2 (16384 : ℕ) e₂ d) :
    Rime.Constants.moment 16384 (Rime.Mldsa87.sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤
      .ofReal (exp (16383 * (1792 * e₁ + 2048 * e₂ + 2 ^ (-118.1 : ℝ)))) := by
  let f (v : ℕ × ℕ) (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have one : ∀ {v : ℕ × ℕ} {e : ℝ}, 0 < (v.1 : ℝ) / v.2 → SampClose v.1 v.2 (16384 : ℕ) e d →
      ∑' y, f v y ≤ .ofReal (exp (16383 * e)) := fun {v e} p h => by
    have := h.1
    rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
    refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
    simp only [f]
    rw [gauss_DV p, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
  have c0 : 0 ≤ 1 / (1 - voidCap) := by unfold voidCap; norm_num
  have e : ∀ x : Pair, Rime.Mldsa87.sampLaw v₁ v₂ x ^ (16384 : ℝ) * gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2) x ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - voidCap)) ^ (16384 : ℝ)) * ((∏ i, f v₁ (x.1 i)) * ∏ i, f v₂ (x.2 i)) := fun x => by
    have := (sampLaw_le hM x).trans (mul_le_mul_right (some_le hM x) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    have nt : ∀ {n} (s : ℝ) (z : Fin n → ℤ), ∏ i, gauss s 0 (z i) ≠ ⊤ := fun s z => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    rw [Gauss.gauss₂_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_ne_top (nt _ _) (nt _ _), ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
    ring
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [Scores.Proof.tsum_pi_prod fun (_ : Fin (7 * 256)) => f v₁, Scores.Proof.tsum_pi_prod fun (_ : Fin (8 * 256)) => f v₂]
  simp only [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (mul_le_mul' (pow_le_pow_left' (one p₁ h₁) _)
    (pow_le_pow_left' (one p₂ h₂) _))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 2; push_cast; ring

end Pingo.Scores.Fixed
