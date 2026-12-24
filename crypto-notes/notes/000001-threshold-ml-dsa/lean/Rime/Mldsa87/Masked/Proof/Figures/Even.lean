import Rime.Mldsa87.Masked.Proof.Figures.Pick
import Rime.Proof.Figures.EvenTail
open Common Common.Challenge
set_option maxRecDepth 8000
set_option exponentiation.threshold 2100
namespace Rime.Mldsa87.MaskedForm.Constants
open Classical Finset Shared.Games Real
open Rime.Lemmas.SampleInBall (ball mem_ball card_ball)
open Common.Challenge (failCount failCount_eq_dp)
open Rime.Constants (chance_unif chance_map chance_mono chance_or chance_some tail exp_neg_le)
open scoped ENNReal
attribute [local irreducible] sampleInBall Lemmas.SampleInBall.ball Challenge.ball Sib.run Sib.hits failCount
theorem both : Challenge.ball 60 = Lemmas.SampleInBall.ball 60 := by ext; rw [Challenge.mem_ball, Lemmas.SampleInBall.mem_ball]; rfl
theorem card_out : (Fintype.card Out : ℝ) = 256 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem card_seed : (Fintype.card (B 64) : ℝ) = 2 ^ 512 := by simp; norm_num
theorem few_fail : failCount 248 (List.range' 196 60) * (10000 * 2 ^ 331) ≤ 9502 * 256 ^ 248 := by
  rw [failCount_eq_dp]; decide +kernel
theorem ball_le : 10000 * (Nat.choose 256 60 * 2 ^ 60) ≤ 10103 * 2 ^ 257 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel
theorem ball_le' : (#(Lemmas.SampleInBall.ball 60) : ℝ) ≤ 1.0103 * 2 ^ 257 := by
  have : (10000 : ℝ) * ((Nat.choose 256 60 : ℝ) * 2 ^ 60) ≤ 10103 * 2 ^ 257 := by exact_mod_cast ball_le
  rw [card_cast]; linarith
theorem counts : ∃ k f : ℕ, f * (10000 * 2 ^ 331) ≤ 9502 * 256 ^ 248 ∧ ∀ (Q : Option Challenge → Prop) (n : ℕ),
    k * (∑ c ∈ Lemmas.SampleInBall.ball 60, if Q (some c) then 1 else 0) + 256 ^ 8 * f * (if Q none then 1 else 0) = n →
    chance (unif Out) (fun o => Q (Sib.run (List.ofFn o))) = .ofReal (n / Fintype.card Out) ∧ n ≤ Fintype.card Out :=
  ⟨_, _, few_fail, fun Q n h => by
    have e := Sib.count_law Q
    rw [both, h] at e
    subst e
    exact ⟨chance_unif _, card_le_univ _⟩⟩
theorem runs_out : chance (unif Out) (fun o => Sib.run (List.ofFn o) = none) ≤ .ofReal (0.9502 / 2 ^ 331) := by
  obtain ⟨k, f, h1, h⟩ := counts
  have h2 : (f : ℝ) * (10000 * 2 ^ 331) ≤ 9502 * 256 ^ 248 := by exact_mod_cast h1
  rw [(h (· = none) (256 ^ 8 * f) (by
    rw [if_pos rfl, mul_one, sum_eq_zero, mul_zero, zero_add]; exact fun c _ => if_neg (Option.some_ne_none c))).1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [card_out, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (256 : ℝ) ^ 256 = 256 ^ 8 * 256 ^ 248 by rw [← pow_add]]
  generalize (256 : ℝ) ^ 248 = y at h2 ⊢
  generalize (2 : ℝ) ^ 331 = z at h2 ⊢
  linarith
theorem gives {c : Challenge} (hc : c ∈ Lemmas.SampleInBall.ball 60) :
    chance (unif Out) (fun o => Sib.run (List.ofFn o) = some c) ≤ .ofReal (1 / #(Lemmas.SampleInBall.ball 60)) := by
  obtain ⟨k, f, -, h⟩ := counts
  have h2 := (h (· ≠ none) (k * #(Lemmas.SampleInBall.ball 60)) (by
    rw [if_neg (by simp), mul_zero, add_zero, card_eq_sum_ones]
    exact congrArg _ (sum_congr rfl fun c _ => if_pos (Option.some_ne_none c)))).2
  have h3 : (k : ℝ) * #(Lemmas.SampleInBall.ball 60) ≤ Fintype.card Out := by exact_mod_cast h2
  rw [(h (· = some c) k (by
    rw [if_neg (by simp), mul_zero, add_zero, sum_eq_single_of_mem c hc, if_pos rfl, mul_one]
    exact fun c' _ ne => if_neg fun e => ne (Option.some.inj e))).1]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (card_cast ▸ card_pos), one_mul]
theorem share {c : Challenge} (hc : c ∈ Lemmas.SampleInBall.ball 60) :
    chance (unif Out) (sampleInBall · = c) ≤ .ofReal ((1 + 0.96 / 2 ^ 74) / #(Lemmas.SampleInBall.ball 60)) := by
  have hc0 : (0 : ℝ) < #(Lemmas.SampleInBall.ball 60) := card_cast ▸ card_pos
  refine (chance_mono fun o ho => ?_).trans ((chance_or _ _ _).trans ((add_le_add (gives hc) runs_out).trans ?_))
  · cases h : Sib.run (List.ofFn o) with
    | none => exact .inr rfl
    | some c' => exact .inl (by rw [← ho, Sib.tie h])
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    rw [le_div_iff₀ hc0]
    calc _ ≤ 0.9502 / 2 ^ 331 * (1.0103 * 2 ^ 257 : ℝ) := by gcongr; exact ball_le'
      _ ≤ _ := by norm_num
theorem light : chance (unif Out) (fun o => #{k | sampleInBall o k ≠ 0} ≠ 60) ≤ .ofReal (0.9502 / 2 ^ 331) := by
  refine (chance_mono fun o ho => ?_).trans runs_out
  cases h : Sib.run (List.ofFn o) with
  | none => rfl
  | some c => exact absurd (by rw [Sib.tie h]; exact (Challenge.mem_ball.1 (Sib.run_mem h)).2) ho
theorem drawn_chance (g : Table) (E : Challenge → Prop) :
    chance (drawn g) E = .ofReal (#{x | E (sampleInBall (g x))} / 2 ^ 512) := by
  rw [drawn, chance_map, chance_unif, card_seed]
theorem drawn_apply (g : Table) (c : Challenge) : drawn g c = .ofReal (#{x | sampleInBall (g x) = c} / 2 ^ 512) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (drawn_chance g (· = c)).trans ?_
  congr!
theorem few_uneven : chance (unif Table) (¬ EvenTable ·) ≤ .ofReal (2 ^ (-250 : ℤ)) := by
  have hc0 : (0 : ℝ) < #(Lemmas.SampleInBall.ball 60) := card_cast ▸ card_pos
  have hB : (#(Lemmas.SampleInBall.ball 60) : ℝ) ≤ 3 * 2 ^ 256 := ball_le'.trans (by norm_num)
  set n : ℝ := ((#(Lemmas.SampleInBall.ball 60) : ℕ) : ℝ) with hn
  have split : ∀ g : Table, ¬ EvenTable g → (∃ c ∈ Lemmas.SampleInBall.ball 60, 2 ^ 512 * ((1 + 1 / 2 ^ 74) / n) < #{x | sampleInBall (g x) = c}) ∨
      (2 ^ 438 : ℝ) < #{x | #{k | sampleInBall (g x) k ≠ 0} ≠ 60} := by
    intro g hg
    by_contra h
    push Not at h
    refine hg ⟨fun c hw => ?_, ?_⟩
    · rw [drawn_apply, ← card_cast]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hc : c ∈ Lemmas.SampleInBall.ball 60
      · rw [div_le_iff₀ (by positivity), mul_comm]
        refine (h.1 c hc).trans (le_of_eq ?_)
        rw [← hn]; norm_num
      · rw [filter_false_of_mem fun x _ (e : sampleInBall (g x) = c) => hc (Lemmas.SampleInBall.mem_ball.2 ⟨e ▸ Sib.trit _, hw⟩)]
        simp only [card_empty, Nat.cast_zero, zero_div]; positivity
    · rw [drawn_chance]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      refine le_trans (le_of_eq (by congr!)) (h.2.trans (by norm_num))
  have one : ∀ c ∈ Lemmas.SampleInBall.ball 60, chance (unif Table) (fun g => 2 ^ 512 * ((1 + 1 / 2 ^ 74) / n) < #{x | sampleInBall (g x) = c}) ≤
      .ofReal (1 / 2 ^ 509) := fun c hc => by
    have := tail (α := B 64) (sampleInBall · = c) (l := 1 / 2 ^ 80) (2 ^ 512 * ((1 + 1 / 2 ^ 74) / n)) (share hc)
      (by positivity) (by positivity) (by norm_num)
    refine le_trans (le_of_eq (by congr!)) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [card_seed, ← neg_sub]
    refine exp_neg_le 509 ?_
    have e : 1 / 2 ^ 80 * (2 ^ 512 * ((1 + 1 / 2 ^ 74) / n)) - 2 ^ 512 * ((1 + 0.96 / 2 ^ 74) / n) * (1 / 2 ^ 80 + (1 / 2 ^ 80) ^ 2) =
        (2 ^ 432 * (0.04 / 2 ^ 74 - 1 / 2 ^ 80 - 0.96 / 2 ^ 154)) / n := by field_simp; ring
    rw [e, le_div_iff₀ hc0]
    calc _ ≤ ((509 : ℕ) : ℝ) * 0.6931471808 * (3 * 2 ^ 256) := by gcongr
      _ ≤ _ := by norm_num
  have two : chance (unif Table) (fun g => (2 ^ 438 : ℝ) < #{x | #{k | sampleInBall (g x) k ≠ 0} ≠ 60}) ≤
      .ofReal (1 / 2 ^ 251) := by
    have := tail (α := B 64) (fun o : Out => #{k | sampleInBall o k ≠ 0} ≠ 60) (l := 1) (2 ^ 438) light
      (by positivity) zero_le_one le_rfl
    refine le_trans (le_of_eq (by congr!)) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [card_seed, ← neg_sub]
    exact exp_neg_le 251 (by norm_num)
  refine (chance_mono split).trans ((chance_or _ _ _).trans ((add_le_add ((chance_some _ _ _).trans
    (sum_le_sum one)) two).trans ?_))
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have : n * (1 / 2 ^ 509) ≤ 3 * 2 ^ 256 * (1 / 2 ^ 509) := by gcongr
  refine (add_le_add this le_rfl).trans ?_
  norm_num
end Rime.Mldsa87.MaskedForm.Constants
