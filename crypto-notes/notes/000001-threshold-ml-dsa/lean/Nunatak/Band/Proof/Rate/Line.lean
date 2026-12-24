import Nunatak.Band.Proof.Rate.Attempt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # A bound on the chance of a pass that is linear in the size of `c t₀`

The two tails are convex in `D = Σ |δ_k|`. They sum to under `0.0016` at `D = 0` and to under 1 at `D = 24,176,640`, so a draw fits with chance
at least `0.1683 (1 - D / 24,176,640)`. A linear bound passes to means. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Common
open Finset hiding image
open Nunatak (inner)
open Nunatak.Protocol (Signer ModPair)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_map law_sample pr_eq_law Short)
open scoped BigOperators ENNReal

theorem tail_at (c : ℝ) (a b : ℕ) (B : ℝ) (hc : 0 ≤ c) (h : c * (2.7182818286 ^ a * (100 / 99) ^ b) ≤ B) :
    c * Real.exp (a + b / 100) ≤ B := (mul_le_mul_of_nonneg_left (exp_le_split a b) hc).trans h

theorem exp_chord {x a b l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (h : x ≤ (1 - l) * a + l * b) :
    Real.exp x ≤ (1 - l) * Real.exp a + l * Real.exp b :=
  (Real.exp_le_exp.2 h).trans (convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.2 l1) l0 (sub_add_cancel _ _))

theorem line_numbers {X Y W D : ℝ} (hX : X ≤ 1280 * 2 ^ 19) (hY : Y ≤ 1536 * 2 ^ 18 + 16 * D) (hW : W ≤ 16 * D) (d0 : 0 ≤ D)
    (d1 : D ≤ 24176640) :
    0.1683 * (1 - D / 24176640) ≤ (8376901 / 8380417 : ℝ) ^ 1280 * (8373637 / 8380417 : ℝ) ^ 1536 -
      (8 / 9) ^ 191 * ((8376901 / 8380417 : ℝ) ^ 1280 * Real.exp (1 / 8 * X / 8376901)) *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 8 * Y / 8373637)) -
      (3 / 4) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 3 * W / 8373637)) := by
  have hP := inWindows_ge
  unfold inWindows at hP
  have l0 : 0 ≤ D / 24176640 := by positivity
  have l1 : D / 24176640 ≤ 1 := by rw [div_le_one (by norm_num)]; exact d1
  have eb := exp_chord (x := 1 / 8 * X / 8376901 + 1 / 8 * Y / 8373637) (a := (16 : ℕ) + (3 : ℕ) / 100)
    (b := (21 : ℕ) + (80 : ℕ) / 100) l0 l1 (by push_cast; linarith)
  have eh := exp_chord (x := 1 / 3 * W / 8373637) (a := (0 : ℕ) + (0 : ℕ) / 100) (b := (15 : ℕ) + (40 : ℕ) / 100) l0 l1
    (by push_cast; linarith)
  have b0 := tail_at ((8 / 9) ^ 191) 16 3 0.00157 (by positivity) (by norm_num)
  have b1 := tail_at ((8 / 9) ^ 191) 21 80 0.5005 (by positivity) (by norm_num)
  have h0 := tail_at ((3 / 4) ^ 56) 0 0 0.000001 (by positivity) (by norm_num)
  have h1 := tail_at ((3 / 4) ^ 56) 15 40 0.493 (by positivity) (by norm_num)
  rw [Real.exp_add] at eb
  have c1 : (0 : ℝ) ≤ (8 / 9) ^ 191 := by positivity
  have c2 : (0 : ℝ) ≤ (3 / 4) ^ 56 := by positivity
  generalize D / 24176640 = l at l0 l1 eb eh ⊢
  generalize Real.exp (1 / 8 * X / 8376901) = e1 at eb ⊢
  generalize Real.exp (1 / 8 * Y / 8373637) = e2 at eb ⊢
  generalize Real.exp (1 / 3 * W / 8373637) = e3 at eh ⊢
  generalize Real.exp ((16 : ℕ) + (3 : ℕ) / 100 : ℝ) = f0 at eb b0
  generalize Real.exp ((21 : ℕ) + (80 : ℕ) / 100 : ℝ) = f1 at eb b1
  generalize Real.exp ((0 : ℕ) + (0 : ℕ) / 100 : ℝ) = g0 at eh h0
  generalize Real.exp ((15 : ℕ) + (40 : ℕ) / 100 : ℝ) = g1 at eh h1
  generalize ((8 / 9) ^ 191 : ℝ) = k1 at c1 b0 b1 ⊢
  generalize ((3 / 4) ^ 56 : ℝ) = k2 at c2 h0 h1 ⊢
  generalize ((8376901 / 8380417) ^ 1280 : ℝ) = p1 at hP ⊢
  generalize ((8373637 / 8380417) ^ 1536 : ℝ) = p2 at hP ⊢
  have m0 : 0 ≤ 1 - l := sub_nonneg.2 l1
  have t1 : k1 * (e1 * e2) ≤ (1 - l) * 0.00157 + l * 0.5005 := by
    linarith [mul_le_mul_of_nonneg_left eb c1, mul_le_mul_of_nonneg_left b0 m0, mul_le_mul_of_nonneg_left b1 l0]
  have t2 : k2 * e3 ≤ (1 - l) * 0.000001 + l * 0.493 := by
    linarith [mul_le_mul_of_nonneg_left eh c2, mul_le_mul_of_nonneg_left h0 m0, mul_le_mul_of_nonneg_left h1 l0]
  have hl : 0.998429 * (1 - l) ≤ 1 - k1 * (e1 * e2) - k2 * e3 := by linarith
  calc 0.1683 * (1 - l) ≤ 16858 / 100000 * (0.998429 * (1 - l)) := by linarith
    _ ≤ p1 * p2 * (1 - k1 * (e1 * e2) - k2 * e3) := mul_le_mul hP hl (by positivity) (le_trans (by norm_num) hP)
    _ = _ := by ring

theorem fits_line (δ : Vec 6 ℤ) (S : Signer → ModPair) : 0.1683 * (1 - ((∑ k, |δ k| : ℤ) : ℝ) / 24176640) ≤
    𝔼 ψ' : Vec 6 Fq, 𝔼 ψ : Vec 5 Fq, (if Fits (zSets S) (rSets δ S) (hSets δ) ψ ψ' then (1 : ℝ) else 0) := by
  rcases le_total ((∑ k, |δ k| : ℤ) : ℝ) 24176640 with l | l
  · obtain ⟨hX, hY, hW⟩ := sets_le (zSets S) (rSets δ S) (hSets δ) δ (fun _ => card_zSet _ _) (fun k => card_rSet _ _ _)
      fun k => card_hSet _
    exact (line_numbers hX hY hW (Int.cast_nonneg (sum_nonneg fun _ _ => abs_nonneg _)) l).trans (fits_ge _ _ _)
  · refine le_trans ?_ (expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith

/-- The mean over `w₁` of the size of `c t₀`. -/
def sizeAt (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : ℝ :=
  𝔼 w1 : Vec 6 (ZMod 16), ((∑ k, |scale (cOf H mu w1) (low t) k| : ℤ) : ℝ)

theorem sizeAt_nonneg (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : 0 ≤ sizeAt H mu t :=
  expect_nonneg fun _ _ => Int.cast_nonneg (sum_nonneg fun _ _ => abs_nonneg _)

theorem flat_line (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) :
    0.1683 * (1 - sizeAt H mu t / 24176640) ≤ Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) := by
  have hl : Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) =
      𝔼 v : View, (mean n.draw fun ζ => ind ((flatOut H A t n mu v ζ).2 ≠ none)).toReal := by
    rw [pr_eq_law, law_map, ← mean_ind_true, mean_map, law_flat]
    simp only [mean_bind, mean_pure]
    exact toReal_mean_unif' fun v => mean_le_one _ fun _ => ind_le_one _
  have e : 0.1683 * (1 - sizeAt H mu t / 24176640) =
      𝔼 w1 : Vec 6 (ZMod 16), 0.1683 * (1 - ((∑ k, |scale (cOf H mu w1) (low t) k| : ℤ) : ℝ) / 24176640) := by
    rw [← mul_expect, expect_sub_distrib, expect_const univ_nonempty, ← expect_div, sizeAt]
  rw [hl, e, expect_prod]
  refine expect_le_expect fun w1 _ => ?_
  rw [expect_prod]
  exact flat_ge H A t n mu w1 _ (fits_line _)

/-- An attempt passes at most `lossOf A` less often than a simulated view. -/
theorem attempt_line (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    0.1683 * (1 - sizeAt H mu (image A s) / 24176640) - lossOf A ≤
      Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu) ∧ 0 ≤ lossOf A := by
  have hf := flat_line H A (image A s) n mu
  have hgap := Chain.gapAt_le H A s n mu ⟨h1, h2⟩
  have hfine : 0 ≤ Regularity.fine A := Common.Regularity.Main.meanFine.1 A
  have hloss : gapAt A H s n mu ≤ lossOf A := by unfold lossOf; linarith
  have hev := event_le_add_statDist (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu))
    (law ((·.1.1) <$> attempt (fixedHash H) A s n mu)) {e | e.pass = true}
  rw [statDist_comm] at hev
  have hg : gapAt A H s n mu = statDist (law ((·.1.1) <$> attempt (fixedHash H) A s n mu))
      (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)) := rfl
  have g0 : 0 ≤ gapAt A H s n mu := by rw [hg]; exact statDist_nonneg _ _
  rw [flat_pr_event] at hf
  rw [attempt_pr_event]
  constructor <;> linarith
end Nunatak.Band.RateProof
