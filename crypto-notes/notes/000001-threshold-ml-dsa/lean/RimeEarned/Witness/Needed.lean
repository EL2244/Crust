import RimeEarned.Witness.Bare
import RimeCapped.Witness.AlgebraCombine
import RimeCapped.Proof.Check.Moment
/-! # The lemma on pieces fails without its premises -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Real Common RimeCapped Row
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem share_all {ρ : Row} (hm : ρ.m ≤ 256) {E : Places ρ.m × Challenge → Prop} (h : ∀ y, y.2 ∈ Ball → E y) : share ρ E = 1 := by
  have := Early.nonempty_places hm
  rw [share, filter_congr_decidable, filter_true_of_mem fun y hy => h y (mem_product.1 hy).2, card_product, card_univ, Nat.cast_mul]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Ball_nonempty.card_pos.ne'))
theorem not_mild {ρ : Row} (hm : ρ.m ≤ 256) {x : Centre} (h : ρ.Ω0 - ρ.χ * ρ.level 0 ^ 2 ≤ -200)
    (all : ∀ I, ∀ c ∈ Ball, ρ.admits I c ∧ ρ.level 0 < nu I c x) : ¬ Mild ρ 130 x := fun k => by
  have := k 0 (Nat.zero_le _)
  rw [share_all hm fun y hy => all y.1 y.2 hy] at this
  refine absurd (this.trans (min_le_right ..)) (not_le.2 ?_)
  rw [meanRate, ← mul_assoc, ← pow_succ]
  refine (mul_le_mul_of_nonneg_right (two_pow_le _) (exp_pos _).le).trans_lt ?_
  rw [← exp_add, exp_lt_one_iff]; push_cast; linarith

theorem needed : Needed := fun m h1 h2 => by
  refine ⟨⟨fun I c hc => ((RimeCapped.Wit.stock_fit h1 h2).admits I c hc).2, ?_⟩, ?_⟩
  · refine (mean_congr _ fun x _ => ind_pos (not_mild h2 (by norm_num [RimeCapped.Wit.stock]) fun I c hc => ⟨hc, ?_⟩)).trans (mean_const ..)
    exact lt_of_lt_of_le neg_one_lt_zero (sqrt_nonneg _)
  · intro ρ
    let i₀ : Fin (5 * 256) := ⟨0, by norm_num⟩
    have one : (1 / 9 : ℝ≥0∞) = mean Stock.key fun s => ind (s.1 i₀ = 1) := by
      rw [Ladder.key_eq, Gauss.mean_indep₂]
      simp only [mean_const]
      rw [Gauss.mean_each_coord (fun _ => Ladder.nine) i₀ fun z => ind (z = 1), show Ladder.nine = interval (-4) 8 from rfl, Spectrum.mean_interval]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [ind]
    rw [one, show ρ.piece = ((1024 : ℤ) • ·) <$> Stock.key from if_pos rfl, mean_map']
    refine mean_ind_mono _ fun s _ hs => not_mild h2 (by norm_num [ρ, RimeCapped.Wit.stock]) fun I c hc => ⟨hc, sqrt_pos.2 ?_⟩
    have c0 : c ≠ 0 := by rintro rfl; simpa using (RimeCapped.Wit.mem_ball.1 hc).2
    obtain ⟨j, hj⟩ : ∃ j, scale c s.1 j ≠ 0 := Function.ne_iff.1 fun (e : scale c s.1 = 0) => by
      have := RimeCapped.Wit.scale_injective (n := 5) c0 (a₁ := s.1) (a₂ := 0) (Eq.trans e (scale_zero c).symm)
      simp [this] at hs
    have e (i) : (ρ.shift c (real ((1024 : ℤ) • s))).1 i = (scale c s.1 i : ℤ) := by
      have : (real ((1024 : ℤ) • s)).1 = fun i => (s.1 i : ℝ) := funext fun i => by simp [real]
      rw [cast_scale, ← this]
      exact show ((1 : ℝ) - 0) * scale c (real ((1024 : ℤ) • s)).1 i = _ by ring
    refine add_pos_of_pos_of_nonneg (sum_pos' (fun i _ => div_nonneg (mul_self_nonneg _) (show (0 : ℝ) ≤ 24000 ^ 2 by norm_num)) ⟨j, mem_univ _, ?_⟩)
      (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (Check.var_pos (RimeCapped.Wit.stock_fit h1 h2) I p).le)
    rw [e]
    exact div_pos (mul_self_pos.2 (Int.cast_ne_zero.2 hj)) (show (0 : ℝ) < 24000 ^ 2 by norm_num)
end RimeEarned.Wit
