import Nunatak.Band.Proof.Rate.Accepts
import Nunatak.Band.Proof.Rare
import Nunatak.Band.Proof.Coords
import Nunatak.Band.Statement.Rate
/-! # A simulated view passes with chance at least a tenth of the calm share

Fix `w₁`, so that the challenge `c` and `δ = c t₀` are fixed. The base and the two sent values sum to `(ψ, ψ')`, and a fit of
`ψ` and `ψ'` at the sent values passes the test (`accepts_of_fits`). If a dealer lacks `C`, it names the offsets, and the sent
values read neither `ψ` nor `ψ'`. If a signer lacks `A` or `B`, the offsets are uniform, so the sent values are a uniform
shift of the offsets, and a change of variables makes them independent of `ψ` and `ψ'`. In both cases `ψ` and `ψ'` are
uniform and the sent values are fixed, so a calm challenge passes with chance at least `1/10` (`fits_rate`). -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Finset Function Common
open Nunatak (inner)
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_bind law_pure law_sample law_map challengeOf_fixed pr_eq_law)
open scoped BigOperators ENNReal

/-- The dither `u'_C` that the simulated view uses. -/
def flatU (n : Named) (v : View) : Vec 6 ℤ := if n.J = 2 then fun k =>
    (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k) % 16 else ditherInt (n.u 2)

theorem flatU_bounds (n : Named) (v : View) (k : Fin (6 * 256)) : 0 ≤ flatU n v k ∧ flatU n v k ≤ 15 := by
  unfold flatU
  split_ifs
  · dsimp only
    have h0 := Int.emod_nonneg (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k)
      (by norm_num : (16 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k)
      (by norm_num : (0 : ℤ) < 16)
    constructor <;> omega
  · have := (n.u 2 k).isLt
    simp only [ditherInt]
    constructor <;> omega

theorem flatOut_eq (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (v : View) (ζ : Offsets) :
    flatOut H A t n mu v ζ = shownOf t (Gyre.Online.cOf H mu v.1) n.J (n.parts A (Gyre.Online.cOf H mu v.1) v) ζ v.1
      (flatU n v) := rfl

/-- **A fit of the view passes.** If `ψ` and `ψ'` of the view fit the sets at the sent values, the simulated view passes. -/
theorem pass_of_fits (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (v : View) (ζ : Offsets)
    (hf : Fits (zSets (sentOf (n.parts A (Gyre.Online.cOf H mu v.1) v) ζ))
      (rSets (scale (Gyre.Online.cOf H mu v.1) (low t)) (sentOf (n.parts A (Gyre.Online.cOf H mu v.1) v) ζ))
      (hSets (scale (Gyre.Online.cOf H mu v.1) (low t))) v.2.2 v.2.1) :
    (flatOut H A t n mu v ζ).2 ≠ none := by
  rw [flatOut_eq, shownOf_eq]
  dsimp only
  rw [if_pos]
  · simp
  · exact accepts_of_fits _ _ v.2.2 v.2.1 (by rw [base_add_sent, sum_parts]) (fun k => flatU_bounds n v k) hf

/-- The sent values are the offsets shifted by the sent values at zero offsets. -/
theorem sentOf_add (r : Piece → ModPair) (ζ : Offsets) : sentOf r ζ = sentOf r 0 + ζ := by
  funext i
  simp [sentOf]

/-- If the party lacks `C`, the sent values read neither `ψ` nor `ψ'`. -/
theorem sent_fixed (n : Named) (hJ : n.J = 2) (A : Mat) (c : Fin 256 → ℤ) (v v' : View) (ζ : Offsets) :
    sentOf (n.parts A c v) ζ = sentOf (n.parts A c v') ζ := by
  funext i
  have hi : pieceOf i ≠ n.J := by rw [hJ]; fin_cases i <;> decide
  simp only [sentOf, Named.parts, complete, update_of_ne hi]

/-- A fit at any sent values, for a calm `δ`. -/
theorem fits_rate_at (δ : Vec 6 ℤ) (hδ : ∑ k, |δ k| ≤ 21504000) (S : Signer → ModPair) :
    1 / 10 ≤ 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq, (if Fits (zSets S) (rSets δ S) (hSets δ) ψ ψ' then (1 : ℝ) else 0) :=
  fits_rate _ _ _ δ hδ (fun _ => card_zSet _ _) (fun k => card_rSet _ _ _) (fun k => card_hSet _)

/-- A bound on the chance of a fit at any sent values bounds the chance that the simulated view passes, given `w₁`. -/
theorem flat_ge (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) (b : ℝ)
    (hb : ∀ S : Signer → ModPair, b ≤ 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq,
      (if Fits (zSets S) (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) S) (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ'
        then (1 : ℝ) else 0)) :
    b ≤ 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq,
      (mean n.draw fun ζ => ind ((flatOut H A t n mu (w1, ψ', ψ) ζ).2 ≠ none)).toReal := by
  by_cases hJ : n.J = 2
  · have hd : n.draw = PMF.pure n.offsets := by simp only [Named.draw, if_pos hJ]; rfl
    rw [hd]
    simp only [mean_pure]
    refine le_trans (hb (sentOf (n.parts A (Gyre.Online.cOf H mu w1) (w1, 0, 0)) n.offsets))
      (Finset.expect_le_expect fun ψ' _ => Finset.expect_le_expect fun ψ _ => ?_)
    split_ifs with hf
    · have hp := pass_of_fits H A t n mu (w1, ψ', ψ) n.offsets
        (by rw [sent_fixed n hJ A (Gyre.Online.cOf H mu w1) (w1, ψ', ψ) (w1, 0, 0)]; exact hf)
      simp [ind, hp]
    · exact ENNReal.toReal_nonneg
  · have hd : n.draw = unif Offsets := by simp only [Named.draw, if_neg hJ]
    rw [hd]
    simp only [toReal_mean_unif' fun _ => ind_le_one _]
    have step : ∀ (ψ' : Vec 6 Fq) (ψ : Vec 5 Fq), 𝔼 ζ : Offsets,
        (if Fits (zSets ζ) (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) ζ)
          (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ' then (1 : ℝ) else 0) ≤
        𝔼 ζ : Offsets, (ind ((flatOut H A t n mu (w1, ψ', ψ) ζ).2 ≠ none)).toReal := by
      intro ψ' ψ
      have tr := Fintype.expect_equiv (Equiv.addLeft (sentOf (n.parts A (Gyre.Online.cOf H mu w1) (w1, ψ', ψ)) 0))
        (fun ζ => if Fits (zSets (sentOf (n.parts A (Gyre.Online.cOf H mu w1) (w1, ψ', ψ)) 0 + ζ))
          (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) (sentOf (n.parts A (Gyre.Online.cOf H mu w1) (w1, ψ', ψ)) 0 + ζ))
          (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ' then (1 : ℝ) else 0)
        (fun ζ => if Fits (zSets ζ) (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) ζ)
          (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ' then (1 : ℝ) else 0) (fun ζ => rfl)
      rw [← tr]
      refine Finset.expect_le_expect fun ζ _ => ?_
      split_ifs with hf
      · have hp := pass_of_fits H A t n mu (w1, ψ', ψ) ζ (by rw [sentOf_add]; exact hf)
        simp [ind, hp]
      · exact ENNReal.toReal_nonneg
    calc b = 𝔼 _ζ : Offsets, b := (Fintype.expect_const _).symm
      _ ≤ 𝔼 ζ : Offsets, 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq,
          (if Fits (zSets ζ) (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) ζ)
            (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ' then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun ζ _ => hb ζ
      _ = 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq, 𝔼 ζ : Offsets,
          (if Fits (zSets ζ) (rSets (scale (Gyre.Online.cOf H mu w1) (low t)) ζ)
            (hSets (scale (Gyre.Online.cOf H mu w1) (low t))) ψ ψ' then (1 : ℝ) else 0) := by
          rw [Finset.expect_comm]
          refine Finset.expect_congr rfl fun ψ' _ => ?_
          rw [Finset.expect_comm]
      _ ≤ _ := Finset.expect_le_expect fun ψ' _ => Finset.expect_le_expect fun ψ _ => step ψ' ψ

/-- **At a calm challenge the simulated view passes with chance at least `1/10`**, given `w₁`. -/
theorem flat_calm (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (w1 : Vec 6 (ZMod 16))
    (hc : Calm t (Gyre.Online.cOf H mu w1)) :
    1 / 10 ≤ 𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq,
      (mean n.draw fun ζ => ind ((flatOut H A t n mu (w1, ψ', ψ) ζ).2 ≠ none)).toReal :=
  flat_ge H A t n mu w1 _ (fits_rate_at _ hc)

end Nunatak.Band.RateProof

namespace Nunatak.Band
open Classical Finset Common RateProof
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_bind law_pure law_sample law_map challengeOf_fixed pr_eq_law)
open scoped BigOperators ENNReal

/-- **A simulated view passes** with chance at least a tenth of the calm share. -/
theorem flatPasses : FlatPasses := by
  intro H A t n mu
  have hl : Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) =
      𝔼 v : View, (mean n.draw fun ζ => ind ((flatOut H A t n mu v ζ).2 ≠ none)).toReal := by
    rw [pr_eq_law, law_map, ← mean_ind_true, mean_map, law_flat]
    simp only [mean_bind, mean_pure]
    exact toReal_mean_unif' fun v => mean_le_one _ fun _ => ind_le_one _
  have hc : calmShare H t mu = 𝔼 w1 : Vec 6 (ZMod 16), (ind (Calm t (Gyre.Online.cOf H mu w1))).toReal := by
    rw [calmShare, pr_eq_law, law_map, law_sample, ← mean_ind_true, mean_map]
    exact toReal_mean_unif' fun _ => ind_le_one _
  rw [hl, hc, expect_prod, Finset.expect_div]
  refine Finset.expect_le_expect fun w1 _ => ?_
  rw [expect_prod]
  by_cases h : Calm t (Gyre.Online.cOf H mu w1)
  · have e : (ind (Calm t (Gyre.Online.cOf H mu w1))).toReal = 1 := by simp [ind, h]
    rw [e]
    exact flat_calm H A t n mu w1 h
  · have e : (ind (Calm t (Gyre.Online.cOf H mu w1))).toReal = 0 := by simp [ind, h]
    rw [e, zero_div]
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ENNReal.toReal_nonneg

end Nunatak.Band
