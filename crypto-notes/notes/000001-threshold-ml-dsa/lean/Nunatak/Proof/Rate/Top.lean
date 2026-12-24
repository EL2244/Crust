import Nunatak.Proof.Rate.Link
import Nunatak.Proof.Rate.Gap
import Nunatak.Proof.Rate.Ideal
import Nunatak.Proof.Honest.FromStart
import Gyre.Online.Proof.RateCount
import Common.Regularity.Proof.Mean
import Common.Regularity.Proof.Num
import Common.Regularity.Proof.FineEnv
/-! # Honest parties sign often

For each hidden attempt piece, a uniform hidden nonce piece passes at least `κ` times as often as a nonce of the stock range
fits the windows. A nonce fits as often as with a uniform `w`, up to half the term for the matrix, and `κ ≤ 7/2`. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common Common.Regularity RateProof
open Finset hiding image
open LowerBounds.Exact (law)
open Gyre.Online (law_bind law_pure law_sample law_map pr_eq_law kappa kappaRange)
open scoped BigOperators ENNReal

theorem coarse_eq (A : Mat) : coarse A = eps A := rfl
theorem coarse_nonneg (A : Mat) : 0 ≤ coarse A := (fineLe A).1.trans (fineLe A).2

theorem coarseSmall : CoarseSmall := by
  refine ⟨coarse_nonneg, ?_⟩
  have h : 𝔼 A, coarse A ≤ 1 / 2 ^ 189 := meanEps Regularity.mean
  rw [← mul_expect]
  generalize 𝔼 A, coarse A = x at h
  have e : (1 : ℝ) / 2 ^ 188 = 2 * (1 / 2 ^ 189) := by norm_num
  have p : (0 : ℝ) < 1 / 2 ^ 189 := by positivity
  linarith

theorem toReal_mean_ind {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] :
    (mean (unif α) fun a => ind (E a)).toReal = 𝔼 a, if E a then (1 : ℝ) else 0 := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ind_ne_top _, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (sum_congr rfl fun a _ => ?_)
  by_cases h : E a <;> simp [ind, h]

theorem goodShare_eq (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : goodShare H t mu =
    (mean (unif (Vec 6 (ZMod 16))) fun w1 => ind (Whole (cOf H mu w1) ∧ CalmChallenge t (cOf H mu w1))).toReal := by
  rw [goodShare, pr_eq_law, law_map, law_sample, ← mean_ind_true, mean_map]

/-- The rate for fixed attempt pieces. -/
theorem good_rate {H : Bytes → Out} {A : Mat} {s : Pair} (hs : Gyre.Online.Short s) (mu : Bytes) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : goodShare H (image A s) mu / 8 - 7 / 4 * coarse A ≤
      (mean (unif NoncePiece) fun x => ind (Good H A s mu (update X J x) P)).toReal := by
  have h1 := ideal _ (windows_valid (H := H) (A := A) (mu := mu) (P := P) hs)
  have h2 := gap A _ (windows_valid (H := H) (A := A) (mu := mu) (P := P) hs)
  have h3 := count_good (H := H) (A := A) (mu := mu) (P := P) hs J X
  have e : goodShare H (image A s) mu = 𝔼 a, if (windows H A s mu P).good a then (1 : ℝ) else 0 := by
    rw [goodShare_eq, ← toReal_mean_ind]; rfl
  rw [e, toReal_mean_ind, coarse_eq]
  have k := kappaRange
  have p : 0 ≤ eps A := coarse_nonneg A
  have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans k.1)
  have h5 := mul_le_mul_of_nonneg_right k.2 p
  rw [mul_sub] at h4
  linarith

/-- **Honest parties sign often.** -/
theorem honestRate : HonestRate := by
  intro R H E M p a s piece st v msg hR h1 h2 hsum
  rw [signsFrom_eq R H E p a s piece st v msg h1 h2 hsum, mean_comm]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)).1
    (le_mean _ fun y _ => ?_)
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (mean_ind_ne_top _ _)).2
    (good_rate ⟨h1, h2⟩ _ (hidden p v) v.X (update v.P (hidden p v) y))) (mean_ind_mono _ fun x _ hx => ?_)
  exact ⟨passesBoth_of_roomy hR H a s piece v.roles _ _ _ msg hsum _ rfl hx.2.1 hx.2.2, hx.1⟩

end Nunatak.Protocol
