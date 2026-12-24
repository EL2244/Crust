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
import Glaze.Statement.KeyCheck
import Pingo.Scores.Statement.Shells
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Pingo.Relation.Proof.Batch
import Pingo.Relation.Proof.Affine
import Glaze.Proof.Spectrum
import Glaze.Finer.JointTest.Statement.Nonce
import Glaze.Centred.JointTest.Statement.Steer
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Finer.JointTest.Statement.Held
import Glaze.Centred.JointTest.Statement.Core
-- A copy of a part of `Pingo.Squares.Proof.Roots` for lists of rows, files and three widths, cut to what is used here.
/-! # Self-adjoint elements at the roots -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation Real Common.Negacyclic
open Glaze (Elt avg sd)
open Glaze.Proof

/-- `cos(π (2 j + 1) t/256)`. -/
def wave (j t : ℕ) : ℝ := cos (π * ((2 * j + 1) * t : ℕ) / 256)
/-- The value at root `j` of the self-adjoint element with the given 128 coefficients. -/
def val (a : Fin 128 → ℝ) (j : ℕ) : ℝ := ∑ t, a t * ((if t = 0 then 1 else 2) * wave j t)
theorem value_re (a : Elt) (j : Fin 256) : (Glaze.value a j).re = ∑ k, a k * wave j k := by
  unfold Glaze.value
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul, Glaze.root, ← Complex.exp_nat_mul, wave, ← Complex.exp_ofReal_mul_I_re]
  congr 3; push_cast; ring

theorem conj_wave (j : ℕ) : conj (fun k : Fin 256 => wave j k) = fun k : Fin 256 => wave j k := funext fun k => by
  unfold conj
  split_ifs with h
  · rw [h]
  · have hv : (-k).val = 256 - k.val := by rw [Fin.val_neg, if_neg h]
    beta_reduce
    rw [hv, wave, wave, show π * ((2 * j + 1) * (256 - k.val) : ℕ) / 256 =
      π - π * ((2 * j + 1) * k.val : ℕ) / 256 + j * (2 * π) by push_cast [Nat.cast_sub k.2.le]; ring,
      cos_add_nat_mul_two_pi, cos_pi_sub, neg_neg]

theorem value_whole (a : Fin 128 → ℝ) (j : Fin 256) : (Glaze.value (whole a) j).re = val a j := by
  rw [value_re, dot_whole a (conj_wave j)]; rfl

theorem val_rev (a : Fin 128 → ℝ) (j : Fin 256) : val a j.rev = val a j := sum_congr rfl fun t _ => by
  have := j.2
  rw [wave, wave, Fin.val_rev, show 256 - (j.val + 1) = 255 - j.val by omega, show π * ((2 * (255 - j.val) + 1) * t.val : ℕ) / 256 =
    -(π * ((2 * j.val + 1) * t.val : ℕ) / 256) + t.val * (2 * π) by push_cast [Nat.cast_sub (show j.val ≤ 255 by omega)]; ring,
    cos_add_nat_mul_two_pi, cos_neg]

theorem value_conj (a : Elt) (j : Fin 256) : Glaze.value (conj a) j = starRingEnd ℂ (Glaze.value a j) := by
  unfold Glaze.value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => ((conj a k : ℝ) : ℂ) * Glaze.root j ^ (k : ℕ)]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp [conj]
  · have h1 : (-k).val + k.val = 256 := by
      have := k.2
      have : k.val ≠ 0 := fun e => hk (Fin.ext e)
      rw [Fin.val_neg, if_neg hk]; omega
    have h2 : Glaze.root j ^ (-k).val * Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    rw [conj, if_neg (neg_ne_zero.2 hk), neg_neg]
    push_cast
    linear_combination (-(a k : ℂ) * starRingEnd ℂ (Glaze.root j ^ k.val)) * h2 + ((a k : ℂ) * Glaze.root j ^ (-k).val) * h3

theorem value_mul (a b : Elt) (j : Fin 256) : Glaze.value (mul a b) j = Glaze.value a j * Glaze.value b j := value_times a b j

theorem value_gram (a : Elt) (j : Fin 256) : Glaze.value (mul a (conj a)) j = (‖Glaze.value a j‖ ^ 2 : ℝ) := by
  rw [value_mul, value_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Pingo.Squares
