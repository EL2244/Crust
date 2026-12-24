import Common.Tools.ChallengeTie
import Common.Tools.ChallengeUniform
import Rime.Proof.Figures.EvenTail
import Rime.Proof.Figures.Pick
open Common Common.Challenge
set_option maxRecDepth 8000
set_option exponentiation.threshold 2100
namespace Rime.Constants
open Classical Finset Shared.Games Real
open Rime.Lemmas.SampleInBall (ball mem_ball card_ball)
open scoped ENNReal
attribute [local irreducible] Common.sampleInBall Lemmas.SampleInBall.ball Challenge.ball Challenge.sampleInBall
theorem mem_both {c : Challenge} : c ∈ Challenge.ball 49 ↔ c ∈ Lemmas.SampleInBall.ball 49 := by rw [Challenge.mem_ball, Lemmas.SampleInBall.mem_ball]; rfl
theorem card_out : (Fintype.card Out : ℝ) = 256 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem card_seed : (Fintype.card (B 48) : ℝ) = 2 ^ 384 := by simp; norm_num
theorem few_fail : failCount 248 (List.range' 207 49) * 2 ^ 400 ≤ 256 ^ 248 := by
  rw [failCount_eq_dp]; decide +kernel
theorem ball_le : Nat.choose 256 49 * 2 ^ 49 ≤ 3 * 2 ^ 224 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel
theorem runs_out : chance (unif Out) (fun o => Challenge.sampleInBall (List.ofFn o) = none) ≤ .ofReal (1 / 2 ^ 400) := by
  have h : #{o : Out | Challenge.sampleInBall (List.ofFn o) = none} = 256 ^ 8 * failCount 248 (List.range' 207 49) := by
    rw [← count_fail 248, streamCount]; congr!
  have h2 : (failCount 248 (List.range' 207 49) : ℝ) * 2 ^ 400 ≤ 256 ^ 248 := by exact_mod_cast few_fail
  rw [chance_unif]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [card_out, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((#{o : Out | Challenge.sampleInBall (List.ofFn o) = none} : ℕ) : ℝ) =
      256 ^ 8 * (failCount 248 (List.range' 207 49) : ℝ) := by rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc _ = 256 ^ 8 * ((failCount 248 (List.range' 207 49) : ℝ) * 2 ^ 400) := by rw [← mul_assoc, ← this]; congr!
    _ ≤ 256 ^ 8 * 256 ^ 248 := by gcongr
    _ = _ := by rw [← pow_add, one_mul]
theorem gives {c : Challenge} (hc : c ∈ Lemmas.SampleInBall.ball 49) :
    chance (unif Out) (fun o => Challenge.sampleInBall (List.ofFn o) = some c) ≤ .ofReal (1 / #(Lemmas.SampleInBall.ball 49)) := by
  have hb : Challenge.ball 49 = Lemmas.SampleInBall.ball 49 := by ext; exact mem_both
  have h : #{o : Out | Challenge.sampleInBall (List.ofFn o) = some c} = hits 248 := by
    rw [← count_some 248 (mem_both.2 hc), streamCount]; congr!
  have h2 : hits 248 * #(Lemmas.SampleInBall.ball 49) ≤ Fintype.card Out := by
    rw [← hb, ← count_success 248, streamCount]
    exact (card_le_univ _).trans (le_of_eq (by congr!))
  have h3 : (hits 248 : ℝ) * #(Lemmas.SampleInBall.ball 49) ≤ Fintype.card Out := by exact_mod_cast h2
  rw [chance_unif]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (card_cast ▸ card_pos), one_mul]
  refine le_trans (le_of_eq ?_) h3
  rw [← h]; congr!
theorem share {c : Challenge} (hc : c ∈ Lemmas.SampleInBall.ball 49) :
    chance (unif Out) (Common.sampleInBall · = c) ≤ .ofReal ((1 + 1 / 2 ^ 100) / #(Lemmas.SampleInBall.ball 49)) := by
  have hc0 : (0 : ℝ) < #(Lemmas.SampleInBall.ball 49) := card_cast ▸ card_pos
  have hB : (#(Lemmas.SampleInBall.ball 49) : ℝ) ≤ 3 * 2 ^ 224 := by rw [Lemmas.SampleInBall.card_ball]; exact_mod_cast ball_le
  refine (chance_mono fun o ho => ?_).trans ((chance_or _ _ _).trans ((add_le_add (gives hc) runs_out).trans ?_))
  · cases h : Challenge.sampleInBall (List.ofFn o) with
    | none => exact .inr rfl
    | some c' => exact .inl (by rw [← ho, tie h])
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    rw [le_div_iff₀ hc0]
    calc _ ≤ 1 / 2 ^ 400 * (3 * 2 ^ 224 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
theorem light : chance (unif Out) (fun o => #{k | Common.sampleInBall o k ≠ 0} ≠ 49) ≤ .ofReal (1 / 2 ^ 400) := by
  refine (chance_mono fun o ho => ?_).trans runs_out
  cases h : Challenge.sampleInBall (List.ofFn o) with
  | none => rfl
  | some c => exact absurd (by rw [tie h]; exact (Challenge.mem_ball.1 (sampleInBall_mem h)).2) ho
theorem drawn_chance (g : Table) (E : Challenge → Prop) :
    chance (drawn g) E = .ofReal (#{x | E (Common.sampleInBall (g x))} / 2 ^ 384) := by
  rw [drawn, chance_map, chance_unif, card_seed]
theorem drawn_apply (g : Table) (c : Challenge) : drawn g c = .ofReal (#{x | Common.sampleInBall (g x) = c} / 2 ^ 384) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (drawn_chance g (· = c)).trans ?_
  congr!
theorem fewUneven : FewUneven := by
  have hc0 : (0 : ℝ) < #(Lemmas.SampleInBall.ball 49) := card_cast ▸ card_pos
  have hB : (#(Lemmas.SampleInBall.ball 49) : ℝ) ≤ 3 * 2 ^ 224 := by rw [Lemmas.SampleInBall.card_ball]; exact_mod_cast ball_le
  set n : ℝ := ((#(Lemmas.SampleInBall.ball 49) : ℕ) : ℝ) with hn
  have split : ∀ g : Table, ¬ EvenTable g → (∃ c ∈ Lemmas.SampleInBall.ball 49, 2 ^ 384 * ((1 + 1 / 2 ^ 74) / n) < #{x | Common.sampleInBall (g x) = c}) ∨
      (2 ^ 310 : ℝ) < #{x | #{k | Common.sampleInBall (g x) k ≠ 0} ≠ 49} := by
    intro g hg
    by_contra h
    push Not at h
    refine hg ⟨fun c hw => ?_, ?_⟩
    · rw [drawn_apply, ← card_cast]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hc : c ∈ Lemmas.SampleInBall.ball 49
      · rw [div_le_iff₀ (by positivity), mul_comm]
        refine (h.1 c hc).trans (le_of_eq ?_)
        rw [← hn]; norm_num
      · rw [filter_false_of_mem fun x _ (e : Common.sampleInBall (g x) = c) => hc (Lemmas.SampleInBall.mem_ball.2 ⟨e ▸ sampleInBall_trit _, hw⟩)]
        simp only [card_empty, Nat.cast_zero, zero_div]; positivity
    · rw [drawn_chance]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      refine le_trans (le_of_eq (by congr!)) (h.2.trans (by norm_num))
  have one : ∀ c ∈ Lemmas.SampleInBall.ball 49, chance (unif Table) (fun g => 2 ^ 384 * ((1 + 1 / 2 ^ 74) / n) < #{x | Common.sampleInBall (g x) = c}) ≤
      .ofReal (1 / 2 ^ 477) := fun c hc => by
    have := tail (α := B 48) (Common.sampleInBall · = c) (l := 1 / 2 ^ 75) (2 ^ 384 * ((1 + 1 / 2 ^ 74) / n)) (share hc)
      (by positivity) (by positivity) (by norm_num)
    refine le_trans (le_of_eq (by congr!)) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [card_seed, ← neg_sub]
    refine exp_neg_le 477 ?_
    have e : 1 / 2 ^ 75 * (2 ^ 384 * ((1 + 1 / 2 ^ 74) / n)) - 2 ^ 384 * ((1 + 1 / 2 ^ 100) / n) * (1 / 2 ^ 75 + (1 / 2 ^ 75) ^ 2) =
        (2 ^ 309 * (1 / 2 ^ 75 - 1 / 2 ^ 100 - 1 / 2 ^ 175)) / n := by field_simp; ring
    rw [e, le_div_iff₀ hc0]
    calc _ ≤ ((477 : ℕ) : ℝ) * 0.6931471808 * (3 * 2 ^ 224) := by gcongr
      _ ≤ _ := by norm_num
  have two : chance (unif Table) (fun g => (2 ^ 310 : ℝ) < #{x | #{k | Common.sampleInBall (g x) k ≠ 0} ≠ 49}) ≤
      .ofReal (1 / 2 ^ 251) := by
    have := tail (α := B 48) (fun o : Out => #{k | Common.sampleInBall o k ≠ 0} ≠ 49) (l := 1) (2 ^ 310) light
      (by positivity) zero_le_one le_rfl
    refine le_trans (le_of_eq (by congr!)) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [card_seed, ← neg_sub]
    exact exp_neg_le 251 (by norm_num)
  refine (chance_mono split).trans ((chance_or _ _ _).trans ((add_le_add ((chance_some _ _ _).trans
    (sum_le_sum one)) two).trans ?_))
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have : n * (1 / 2 ^ 477) ≤ 3 * 2 ^ 224 * (1 / 2 ^ 477) := by gcongr
  refine (add_le_add this le_rfl).trans ?_
  norm_num [deltaE]
end Rime.Constants
