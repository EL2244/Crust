import Glaze.Finer.Pingo.Scores.Proof.TwistSpec
import Common.Threshold
import Common.Hardness
import Pingo.Relation.Statement
import Pingo.Masks.Statement.Piece
import Pingo.Seeds.Statement.Responses
import Pingo.Seeds.Statement.Toss
import Pingo.Folding.Statement.FiatShamir
import Pingo.Coin.Statement
import Pingo.Folding.Prime
import Pingo.Squares.Statement.Scan
import Pingo.Relation.Statement.Sound
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Statement.KeyCheck
import Glaze.Finer.JointTest.Statement.Nonce
import Glaze.Finer.JointTest.Statement.Steer
import Pingo.Scores.Statement.Shells
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Glaze.Finer.JointTest.Statement.Held
import Glaze.Finer.JointTest.Statement.Core
import Glaze.Finer.JointTest.Statement.Redraw
import Rime.Model.Functions
import Glaze.Finer.Pingo.Scores.Proof.CheatersSpec
import Glaze.Finer.Pingo.Scores.Proof.Cheaters
import Glaze.Finer.JointTest.Proof.Looks
import Glaze.Finer.JointTest.Proof.NonceMatrix
import Glaze.Finer.JointTest.Proof.SteerFit
import Common.Tools.RingConj
import Glaze.Finer.Pingo.Squares.Proof.Rotation
import Glaze.Finer.Pingo.Squares.Proof.Sizes
import Glaze.Finer.Pingo.Squares.Proof.Tail
import Glaze.Proof.Spectrum
import Pingo.Squares.Proof.Counts
import Glaze.Finer.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Pingo.Squares.Proof.Forms
import Glaze.Finer.Pingo.Squares.Proof.Roots
import Rime.Proof.Figures.Samp
import Rime.Proof.Figures.Accept
import Common.Tools.Renyi
import Pingo.Scores.Proof.Fixed.SharpA
import Pingo.Scores.Proof.Fixed.SharpB
import Pingo.Scores.Proof.Fixed.SharpC
import Pingo.Scores.Proof.Fixed.SharpD
-- A copy of a part of `Pingo.Scores.Proof.Fixed.Sharp` for cells of 11 bits and more signers.
/-! # The price of the sampler at given variances -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset Classical Real JointTest JointTest.Proof Pingo.Coin
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants
open scoped ENNReal
set_option exponentiation.threshold 300

theorem moment_at {v₁ v₂ : ℕ × ℕ} {e₁ e₂ d : ℝ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 5440) (p₁ : 0 < (v₁.1 : ℝ) / v₁.2)
    (p₂ : 0 < (v₂.1 : ℝ) / v₂.2) (h₁ : SampClose v₁.1 v₁.2 (16384 : ℕ) e₁ d) (h₂ : SampClose v₂.1 v₂.2 (16384 : ℕ) e₂ d) :
    Rime.Constants.moment 16384 (Rime.sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤
      .ofReal (exp (16383 * (1280 * e₁ + 1536 * e₂ + 2 ^ (-118.1 : ℝ)))) := by
  let f (v : ℕ × ℕ) (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have one : ∀ {v : ℕ × ℕ} {e : ℝ}, 0 < (v.1 : ℝ) / v.2 → SampClose v.1 v.2 (16384 : ℕ) e d →
      ∑' y, f v y ≤ .ofReal (exp (16383 * e)) := fun {v e} p h => by
    have := h.1
    rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
    refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
    simp only [f]
    rw [gauss_DV p, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
  have c0 : 0 ≤ 1 / (1 - void) := by unfold void; norm_num
  have e : ∀ x : Pair, Rime.sampLaw v₁ v₂ x ^ (16384 : ℝ) * gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2) x ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - void)) ^ (16384 : ℝ)) * ((∏ i, f v₁ (x.1 i)) * ∏ i, f v₂ (x.2 i)) := fun x => by
    have := (sampLaw_le hM x).trans (mul_le_mul_right (samp_some hM x) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    have nt : ∀ {n} (s : ℝ) (z : Fin n → ℤ), ∏ i, gauss s 0 (z i) ≠ ⊤ := fun s z => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    rw [gauss₂_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_ne_top (nt _ _) (nt _ _), ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
    ring
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [Scores.Proof.tsum_pi_prod fun (_ : Fin (5 * 256)) => f v₁, Scores.Proof.tsum_pi_prod fun (_ : Fin (6 * 256)) => f v₂]
  simp only [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (mul_le_mul' (pow_le_pow_left' (one p₁ h₁) _)
    (pow_le_pow_left' (one p₂ h₂) _))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 2; push_cast; ring

end Pingo.Scores.Fixed
