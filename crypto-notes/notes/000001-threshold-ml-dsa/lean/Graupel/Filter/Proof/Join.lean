import Graupel.Filter.Statement
import Graupel.Filter.Proof.Root
import Graupel.Filter.Proof.Coefficient
import Graupel.Filter.Proof.Sum
import Common.Tools.ChallengeLaw
import Common.Tools.Challenge
import Graupel.Proof.Games.Pass.Fr
/-! # The three filters together -/
noncomputable section
namespace Graupel.Filter
open Classical Finset Common Common.Challenge Common.Spectral Graupel.Proof.Games.Pass
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball Ball Common.sampleInBall corr spec

/-- The three filters, on the exact values. -/
def Passes (c : Fin 256 → ℤ) : Prop := ∑ k ∈ near, corr c k ^ 2 ≤ 1250 ∧ (∀ k ∈ Icc 1 127, |corr c k| ≤ 12) ∧
  ∀ j < 128, spec c (zz j) < 391.99
theorem good_of {o : Out} (hc : Common.sampleInBall o ∈ Challenge.ball 49) (h : Passes (Common.sampleInBall o)) :
    GoodChallenge (Common.sampleInBall o) := by
  obtain ⟨trit, w⟩ := mem_ball.1 hc
  refine ⟨⟨o, rfl⟩, ?_, fun k hk => ?_, fun j => ?_, w⟩
  · simpa only [SumFilter, sideSum, polyMul_eq, near] using h.1
  · rw [autocorrelation, if_neg hk, polyMul_eq]
    exact h.2.1 _ (mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => hk (Fin.ext e), Nat.le_of_lt_succ k.2⟩)
  · generalize Common.sampleInBall o = c at *
    have a := approx_near_c trit w.le j
    have b : ‖Spectral.ev (toR c) (zz j)‖ ≤ 19.7988 := by
      refine (abs_le_of_sq_le_sq' (le_trans (le_of_eq ?_) ((h.2.2 j j.2).le.trans (by norm_num))) (by norm_num)).2
      simp [spec, evalAt, Spectral.ev, toR]
    have d : ‖approx j c‖ ≤ 2 ^ 24 * 19.7988 + 35 := by
      have := norm_sub_norm_le (approx j c) (2 ^ 24 * Spectral.ev (toR c) (zz j))
      rw [norm_two_pow] at this; linarith
    have e : (squareAtRoot j c : ℝ) ≤ 392 * 2 ^ 48 := by
      rw [fr₁_cast]; exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans (by norm_num)
    exact_mod_cast e
theorem count_le {X : Type} (s : Finset X) (P A : X → Prop) (B D : ℕ → X → Prop) [DecidablePred P] [DecidablePred A]
    [∀ k, DecidablePred (B k)] [∀ j, DecidablePred (D j)]
    (h : ∀ c, ¬ A c → (∀ k ∈ Icc 1 127, ¬ B k c) → (∀ j < 128, ¬ D j c) → P c) (a : (#(s.filter A) : ℝ) ≤ 0.8818 * #s)
    (hf : ∀ k, 1 ≤ k → k ≤ 127 → (#(s.filter (B k)) : ℝ) ≤ 0.00006 * #s) (hg : ∀ j, (#(s.filter (D j)) : ℝ) ≤ 0.00056 * #s) :
    0.038 * (#s : ℝ) ≤ #(s.filter P) := by
  have split := card_filter_add_card_filter_not (s := s) P
  have sub : #{c ∈ s | ¬ P c} ≤ #(s.filter A) + ∑ k ∈ Icc 1 127, #(s.filter (B k)) + ∑ j ∈ range 128, #(s.filter (D j)) := by
    refine le_trans (card_le_card fun c hc => ?_) ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le)) card_biUnion_le))
    rw [mem_filter] at hc
    simp only [mem_union, mem_biUnion, mem_filter, mem_range, hc.1, true_and]
    by_contra n
    simp only [not_or, not_exists, not_and] at n
    exact hc.2 (h c n.1.1 n.1.2 n.2)
  have b := sum_le_card_nsmul (Icc 1 127) _ _ fun k hk => hf k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
  have c := sum_le_card_nsmul (range 128) _ _ fun j _ => hg j
  rw [Nat.card_Icc, nsmul_eq_mul] at b
  rw [card_range, nsmul_eq_mul] at c
  have s' := Nat.cast_le (α := ℝ).2 sub
  have t := congrArg (Nat.cast (R := ℝ)) split
  have p := Nat.cast_nonneg (α := ℝ) #s
  push_cast at b c s' t
  linarith
theorem real_le {a b x n : ℕ} {r : ℝ} (h : a * x ≤ b * n) (pos : 0 < a) (e : b = r * a) : (x : ℝ) ≤ r * n := by
  refine le_of_mul_le_mul_left (a := (a : ℝ)) ?_ (Nat.cast_pos.2 pos)
  rw [← mul_assoc, mul_comm _ r, ← e]; exact_mod_cast h
theorem passes_count : 0.038 * (#(Challenge.ball 49) : ℝ) ≤ #{c ∈ Challenge.ball 49 | Passes c} :=
  count_le _ _ (fun c => 1250 < ∑ k ∈ near, corr c k ^ 2) (fun k c => 12 < |corr c k|) (fun j c => 391.99 ≤ spec c (zz j))
    (fun _ a b d => ⟨not_lt.1 a, fun k m => not_lt.1 (b k m), fun j m => not_le.1 (d j m)⟩)
    (real_le sum_tail (by norm_num) (by norm_num)) (fun _ a b => real_le (coefficient_tail a b) (by norm_num) (by norm_num))
    fun j => root_tail (zz_pow j)
theorem rate_holds : Rate := by
  have h := event_le_add_excess (PMF.uniformOfFinset Ball Ball_nonempty) ballLaw {c | c ∈ Ball ∧ Passes c}
  have pos : (0 : ℝ) < #Ball := Nat.cast_pos.2 Ball_nonempty.card_pos
  have low : ENNReal.ofReal 0.038 ≤ (PMF.uniformOfFinset Ball Ball_nonempty).toOuterMeasure {c | c ∈ Ball ∧ Passes c} := by
    rw [PMF.toOuterMeasure_uniformOfFinset_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ pos).2 ?_)
    rw [Challenge.ball_eq]
    refine passes_count.trans (Nat.cast_le.2 (card_le_card fun c hc => ?_))
    simp only [mem_filter, Set.mem_ofPred_eq] at hc ⊢; exact ⟨hc.1, hc⟩
  have up : ballLaw.toOuterMeasure {c | c ∈ Ball ∧ Passes c} ≤ chance (unif Out) fun o => GoodChallenge (Common.sampleInBall o) := by
    rw [ballLaw, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ fun o ho => good_of (Challenge.ball_eq ▸ ho.1) ho.2
  have fin : chance (unif Out) (fun o => GoodChallenge (Common.sampleInBall o)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)))
  have small : (1 / 2 ^ 400 : ℝ≥0∞) ≤ .ofReal 0.001 := by
    rw [one_div, ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two (show 10 ≤ 400 by decide))
    rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]; norm_num
  have all := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩)
    (low.trans (h.trans (add_le_add up (excess_ballLaw.trans small))))
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at all
  unfold Rate filterRate; linarith
end Graupel.Filter
