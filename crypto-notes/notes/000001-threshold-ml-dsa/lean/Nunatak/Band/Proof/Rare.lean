import Nunatak.Band.Proof.Arc
import Nunatak.Proof.Rare
import Gyre.Online.Proof.LawCount
/-! # A simulated view rarely passes the test

On an accepted test every coefficient of `ψ` lies in `[1632, q - 1632)` and every coefficient of `ψ'` in
`[3264, q - 3264)`, whatever the offsets, the challenge and the dither. In the simulated view `ψ` and `ψ'` are uniform, so
it passes at most as often as it lands in this product of windows, which is an exact count: about `0.1835` of all views. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open Nunatak (inner card_inner)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_bind law_pure law_sample law_map challengeOf_fixed pr_eq_law cOf mean_unif_ind)
open scoped BigOperators ENNReal

/-- What the simulated view shows, once `w₁`, `ψ'`, `ψ` and the offsets are drawn. -/
def flatOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (v : View) (ζ : Offsets) : Shown :=
  let c := cOf H mu v.1
  let uC : Vec 6 ℤ := if n.J = 2 then fun k =>
      (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k) % 16 else ditherInt (n.u 2)
  shownOf t c n.J (n.parts A c v) ζ v.1 uC

theorem law_flat (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) :
    law (flat (fixedHash H) A t n mu) =
      (unif View).bind fun v => n.draw.bind fun ζ => PMF.pure (flatOut H A t n mu v ζ) := by
  simp only [flat, law_bind, law_sample, challengeOf_fixed, law_pure, PMF.pure_bind]
  rfl

/-- The views whose every `ψ'` and every `ψ` lie in the windows. -/
@[irreducible] def windowed : Finset View :=
  univ ×ˢ (Fintype.piFinset fun _ => inner 3264) ×ˢ (Fintype.piFinset fun _ => inner 1632)

theorem mem_windowed {v : View} (h : (∀ i, 1632 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - 1632) ∧
    ∀ k, 3264 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3264) : v ∈ windowed := by
  unfold windowed
  simp only [mem_product, mem_univ, Fintype.mem_piFinset, inner, mem_filter, true_and]
  exact ⟨h.2, h.1⟩

theorem card_windowed : windowed.card = 16 ^ 1536 * ((q - 6528) ^ 1536 * (q - 3264) ^ 1280) := by
  unfold windowed
  simp only [card_product, card_univ, Fintype.card_piFinset, prod_const, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  rw [card_inner _ (by norm_num), card_inner _ (by norm_num)]

theorem card_view : Fintype.card View = 16 ^ 1536 * (q ^ 1536 * q ^ 1280) := by
  simp only [View, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The exact count behind the bound: `100 (q - 6528)^1536 (q - 3264)^1280 ≤ 19 q^2816`. -/
theorem count_le : windowed.card * 100 ≤ Fintype.card View * 19 := by
  rw [card_windowed, card_view]
  set_option exponentiation.threshold 4096 in decide

/-- A simulated view lands in the windows of an accepted test with chance under `0.19`. -/
theorem windowed_le : mean (unif View) (fun v => ind (v ∈ windowed)) ≤ 19 / 100 := by
  rw [mean_unif_ind]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : (Fintype.card View : ℝ≥0∞) ≠ 0 := by rw [card_view]; positivity
  rw [ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _), mul_comm (19 / 100 : ℝ≥0∞), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
  exact_mod_cast count_le

/-- **A simulated view passes with chance under `0.19`.** -/
theorem rare : Rare := by
  intro H A t n mu
  rw [pr_eq_law, law_map, ← mean_ind_true, mean_map, law_flat]
  have hb : mean ((unif View).bind fun v => n.draw.bind fun ζ => PMF.pure (flatOut H A t n mu v ζ))
      (fun x => ind (x.2 ≠ none)) ≤ 19 / 100 := by
    rw [mean_bind]
    refine le_trans (mean_mono _ fun v _ => ?_) windowed_le
    rw [mean_bind]
    simp only [mean_pure]
    refine mean_le _ fun ζ _ => ind_mono fun h => mem_windowed ?_
    have w := windows_of_accepts h
    rw [sum_parts] at w
    exact w
  have e : ((19 : ℝ≥0∞) / 100).toReal = 19 / 100 := by
    rw [ENNReal.toReal_div]; norm_num
  calc _ ≤ ((19 : ℝ≥0∞) / 100).toReal := ENNReal.toReal_mono (ENNReal.div_lt_top (by simp) (by simp)).ne hb
    _ = 19 / 100 := e
end Nunatak.Band
