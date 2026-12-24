import Gyre.Online.Proof.Plan
import Common.Tools.StatDist
import Common.Tools.Calls
import Common.Regularity.Main
import Common.Ladder.Proof.Convolve
/-! # Loops with a bound, the ratio of geometric sums, and the gap between the two rates -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {α β : Type}

theorem tsum_option' (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  refine (Function.Injective.tsum_eq (Option.some_injective α) ?_).symm.trans (tsum_congr fun a => by simp)
  intro o ho
  cases o with
  | none => simp at ho
  | some a => exact ⟨a, rfl⟩

theorem law_firstSome_succ (p : Closed (Option α)) (n : ℕ) (x : Option α) :
    law (firstSome p (n + 1)) x = law p none * law (firstSome p n) x + ∑' a, law p (some a) * PMF.pure (some a) x := by
  rw [firstSome, law_bind, PMF.bind_apply, tsum_option']
  simp only [Option.elim_none, Option.elim_some, law_pure]

theorem firstLaw : FirstLaw := by
  intro α p n
  induction n with
  | zero => exact ⟨by simp [firstSome, law_pure], fun a => by simp [firstSome, law_pure]⟩
  | succ n ih =>
    refine ⟨?_, fun a => ?_⟩
    · rw [law_firstSome_succ, ih.1, pow_succ']; simp
    · rw [law_firstSome_succ, ih.2, tsum_eq_single a fun b hb => by simp [PMF.pure_apply, Ne.symm hb],
        sum_range_succ', add_mul, PMF.pure_apply, if_pos rfl, mul_one, pow_zero, one_mul, ← mul_assoc, mul_sum]
      simp only [pow_succ']

/-! ## Geometric sums -/
theorem one_le_geo {L : ℕ} {x : ℝ} (hL : 1 ≤ L) (hx : x ≤ 1) : 1 ≤ geo L x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [geo, sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => pow_nonneg (by linarith) _)
theorem geo_anti (L : ℕ) {x y : ℝ} (hy : y ≤ 1) (h : x ≤ y) : geo L y ≤ geo L x :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i
theorem mul_geo (L : ℕ) (x : ℝ) : x * geo L x = 1 - (1 - x) ^ L := by
  have := mul_neg_geom_sum (1 - x) L
  rwa [sub_sub_cancel] at this
theorem mul_geo_mono (L : ℕ) {x y : ℝ} (hy : y ≤ 1) (h : x ≤ y) : x * geo L x ≤ y * geo L y := by
  rw [mul_geo, mul_geo]
  have := pow_le_pow_left₀ (show 0 ≤ 1 - y by linarith) (show 1 - y ≤ 1 - x by linarith) L
  linarith

theorem ratio : Ratio := by
  intro L p a hL p0 p1 a0 a1
  have ha : 0 < geo L a := lt_of_lt_of_le one_pos (one_le_geo hL a1)
  rcases le_total p a with h | h
  · have lo : p ≤ p * geo L p / geo L a := by
      rw [le_div_iff₀ ha]; exact mul_le_mul_of_nonneg_left (geo_anti L a1 h) p0
    have hi : p * geo L p / geo L a ≤ a := by rw [div_le_iff₀ ha]; exact mul_geo_mono L a1 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have hi : p * geo L p / geo L a ≤ p := by
      rw [div_le_iff₀ ha]; exact mul_le_mul_of_nonneg_left (geo_anti L p1 h) p0
    have lo : a ≤ p * geo L p / geo L a := by rw [le_div_iff₀ ha]; exact mul_geo_mono L p1 h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-! ## The gap between a stock pass and its simulation -/
theorem gap (one : LowerBounds.Exact.OneAttempt) (stock : LowerBounds.Exact.StockAttempt) : Gap := by
  intro H A s mu hs
  have key := one H A s mu hs.1 hs.2
  have e := abs_mean_sub_le (law (Prod.fst <$> LowerBounds.Exact.attempt (fixedHash H) A s mu))
    (law (LowerBounds.Exact.simulate (fixedHash H) (image A s) mu))
    (φ := fun v => ind (LowerBounds.Exact.Passes v.2.2)) fun _ => ind_le_one _
  refine le_trans (le_of_eq ?_) (e.trans key)
  congr 2
  have sum : mean (law (Prod.fst <$> LowerBounds.Exact.attempt (fixedHash H) A s mu))
      (fun v => ind (LowerBounds.Exact.Passes v.2.2)) + pass H A s mu none = 1 := by
    rw [pass, ← stock, ← mean_ind_eq, law_map, law_map, mean_map, mean_map, ← mean_add]
    refine (mean_congr _ (g' := fun _ => 1) fun r hr => ?_).trans (mean_const _ _)
    simp only [LowerBounds.Exact.attempt, challengeOf_fixed, pure_bind, law_bind, law_sample, law_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    dsimp only
    split_ifs with h <;> simp [ind, h]
  have t := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at t
  rw [signRate]; linarith

/-! ## The mean of the statistical term -/
set_option exponentiation.threshold 400 in
theorem small_of (h : MeanFine) : Small := by
  have : (𝔼 A, min 1 (7 / 4 * fine A)) ≤ 𝔼 A, 2 * fine A :=
    expect_le_expect fun A _ => (min_le_right _ _).trans (by have := h.1 A; linarith)
  refine this.trans ?_
  rw [← mul_expect]
  calc 2 * 𝔼 A, fine A ≤ 2 * (1 / 2 ^ 395) := by have := h.2; linarith
    _ = 1 / 2 ^ 394 := by rw [pow_succ 2 394]; field_simp
theorem small : Small := small_of Common.Regularity.Main.meanFine
end Gyre.Online
