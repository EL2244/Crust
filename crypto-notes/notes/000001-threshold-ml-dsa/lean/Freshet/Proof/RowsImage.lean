import Freshet.Witness.Rows
import Freshet.Proof.Rows
import Common.Smoothing.Main
import Common.Tools.RoundingCount
/-! # The image of a nonce is nearly uniform at the rows

The sampler is within `1 + 2^-77` of a discrete Gaussian pair (`ShortLived.Draw.pair_ratio`), a rotation leaves that pair
alone (`Common.gauss₂_rot`), and for all but `2^-200` of the matrices the image of a Gaussian pair wider than 7,970 and 1,240
is within `(1 + 2^-240)/(1 - 2^-240)` of uniform (`Common.Smoothing`). The public form is a map of the image. -/
noncomputable section
namespace Freshet.Rows
open Common ShortLived ShortLived.Draw ShortLived.Rows
open scoped ENNReal

theorem spread_ge_of {l : List ℕ} {σ : ℝ} {n : ℕ} (hσ : 0 ≤ σ) (hn : (σ * 5 / 64) ^ 2 ≤ n) (h : n ≤ norm2 l) :
    σ ≤ spread l := by
  rw [spread_eq]
  have h' : (σ * 5 / 64) ^ 2 ≤ (norm2 l : ℝ) := hn.trans (by exact_mod_cast h)
  have := Real.le_sqrt_of_sq_le h'
  nlinarith

theorem rows_wide : ∀ w ∈ rows, 391528 ≤ norm2 w.y1 ∧ 10372 ≤ norm2 w.y2 := by decide +kernel

theorem rowsImageNear_core : RowsImageNear := by
  intro w hw
  obtain ⟨h1, h2⟩ := rows_wide w hw
  obtain ⟨ok, -, -, -⟩ := Freshet.Rows.rows_ok w hw
  have s1 : (7970 : ℝ) ≤ spread w.y1 := spread_ge_of (by norm_num) (by norm_num) h1
  have s2 : (1240 : ℝ) ≤ spread w.y2 := spread_ge_of (by norm_num) (by norm_num) h2
  unfold Core.ImageNear
  have hd : (1 : ℝ≥0∞) / 2 ^ 200 = ENNReal.ofReal (1 / 2 ^ 200) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  refine le_trans (mean_mono _ fun A _ => ?_) (Smoothing.mostly_7970_1240.trans (le_of_eq hd))
  -- a good matrix gives the ratio at every rotation
  by_cases hA : Smoothing.Even (1 / 2 ^ 240) 7970 1240 A
  · have hs := Smoothing.implies (1 / 2 ^ 240) 7970 1240 A (by norm_num) (by norm_num) (by norm_num) hA
    have key : ∀ g : ZMod 512, RatioLe (.ofReal (1 + imageE))
        (w.signer.nonce.map fun y => w.signer.form (image A (rotP g y))) ((unif (Vec 6 Fq)).map w.signer.form) := by
      intro g
      have hp : RatioLe (.ofReal (1 + 1 / 2 ^ 77)) ((pair w.y1 w.y2).map (rotP g))
          ((gauss₂ (spread w.y1) (spread w.y2)).map (rotP g)) := (pair_ratio ok.2.2.1 ok.2.2.2.1).map _
      rw [show (rotP g : Pair → Pair) = fun x => (rot g x.1, rot g x.2) from rfl, gauss₂_rot] at hp
      have hsm := (hs (fun _ => spread w.y1, fun _ => spread w.y2) (0, 0) (fun _ => s1) (fun _ => s2)).1
      have hi := (hp.map (image A)).trans hsm
      have hf := hi.map w.signer.form
      have e1 : PMF.map w.signer.form (PMF.map (image A) (PMF.map (fun x => (rot g x.1, rot g x.2)) (pair w.y1 w.y2))) =
          w.signer.nonce.map fun y => w.signer.form (image A (rotP g y)) := by
        simp only [PMF.map_comp]; rfl
      have e2 : (ENNReal.ofReal (1 + 1 / 2 ^ 77) * ENNReal.ofReal ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240))) =
          ENNReal.ofReal (1 + imageE) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; unfold imageE; ring
      rw [e1, e2] at hf
      exact hf
    simp [key]
  · simp only [ind, if_neg hA]
    split_ifs <;> simp
end Freshet.Rows
