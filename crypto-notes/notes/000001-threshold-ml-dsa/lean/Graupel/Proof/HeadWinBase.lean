import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Win
open Finset Real Mldsa.LawG.VG
open Graupel.Proof.Gate (bounds consts Scale)

theorem nat_eq : natScale = 93954437972059348050 / 1488938569 := by norm_num [natScale, natUnits]
theorem nat_lo : 63101621469 ≤ natScale := by rw [nat_eq]; norm_num
theorem nat_hi : natScale ≤ 63101621470 := by rw [nat_eq]; norm_num
theorem nat_pos : 0 < natScale := lt_of_lt_of_le (by norm_num) nat_lo
theorem tt_real : ((P4 : ℕ) : ℝ) = 349707832321 := by norm_num [P4, P]
theorem tt_int : ((P4 : ℕ) : ℤ) = 349707832321 := by norm_num [P4, P]
theorem tau_lo : 0.001353 ≤ tau := by rw [tau, tt_real, nat_eq]; norm_num
theorem tau_hi : tau ≤ 0.0013531 := by rw [tau, tt_real, nat_eq]; norm_num

theorem entry (c : ℝ) (k : Fin 17) (r : ℚ) (h : consts k = r) (h6 : k.val ≠ 6) (h7 : k.val ≠ 7) : bounds c k = r := by
  simp only [bounds, Cof, if_neg h6, if_neg h7, dif_pos k.2, h]
theorem entry3 (c : ℝ) : bounds c 3 = 25 / 10 ^ 15 :=
  (entry c 3 (25 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry4 (c : ℝ) : bounds c 4 = 28 / 10 ^ 12 :=
  (entry c 4 (28 / 10 ^ 12) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry5 (c : ℝ) : bounds c 5 = 10273812 / 10 ^ 7 :=
  (entry c 5 (10273812 / 10 ^ 7) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry6 (c : ℝ) : bounds c 6 = 33195677938 / natScale := by simp only [bounds, Cof, if_true]; norm_num
theorem entry8 (c : ℝ) : bounds c 8 = 34 / 10 ^ 12 :=
  (entry c 8 (34 / 10 ^ 12) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry9 (c : ℝ) : bounds c 9 = 34 / 10 ^ 12 :=
  (entry c 9 (34 / 10 ^ 12) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry10 (c : ℝ) : bounds c 10 = 34 / 10 ^ 12 :=
  (entry c 10 (34 / 10 ^ 12) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry11 (c : ℝ) : bounds c 11 = 64829420000 :=
  (entry c 11 (64829420000) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry12 (c : ℝ) : bounds c 12 = 34 / 10 ^ 12 :=
  (entry c 12 (34 / 10 ^ 12) rfl (by decide) (by decide)).trans (by norm_num)

theorem cut_lt : exp (-(769 ^ 4 / natScale)) < 1 := by
  rw [exp_lt_one_iff]; exact neg_neg_of_pos (div_pos (by norm_num) nat_pos)
theorem base_lo : 1 / natScale ≤ base := by
  have := exp_pos (-(769 ^ 4 / natScale))
  exact one_div_le_one_div_of_le (mul_pos nat_pos (sub_pos.2 cut_lt)) (by nlinarith [nat_pos])
theorem base_pos : 0 < base := lt_of_lt_of_le (one_div_pos.2 nat_pos) base_lo
theorem one_le_mean {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} (h : uniformMean g = uniformMean f) (hs : ∀ a, 2 ≤ f a + g a) :
    1 ≤ uniformMean f := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ _a : α, (2 : ℝ) ≤ ∑ a, (f a + g a) := sum_le_sum fun a _ => hs a
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
  rw [uniformMean, uniformMean, div_left_inj' hc.ne'] at h
  rw [uniformMean, le_div_iff₀ hc]; linarith
theorem lift_lo (T : Tails) : 1 ≤ lift :=
  one_le_mean (T.2.1 fun x => exp (x / natScale)) fun φ => by
    have a := add_one_le_exp ((smooth φ : ℝ) / natScale)
    have b := add_one_le_exp (((-smooth φ : ℤ) : ℝ) / natScale)
    rw [Int.cast_neg, neg_div] at b ⊢
    linarith
theorem lift_hi (T : Tails) : lift ≤ 1 + 2 / 10 ^ 5 := by
  have h0 : 0 < 1 / natScale := one_div_pos.2 nat_pos
  have h1 : 1 / natScale ≤ 16 / 10 ^ 12 := by rw [nat_eq]; norm_num
  have h := T.2.2 (1 / natScale) (by rw [abs_of_pos h0]; linarith)
  simp only [one_div_mul_eq_div] at h
  have y0 : 0 ≤ 614 * 10 ^ 14 * (1 / natScale) ^ 2 := by positivity
  have y1 : 614 * 10 ^ 14 * (1 / natScale) ^ 2 ≤ 16 / 10 ^ 6 := by nlinarith
  have e := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 614 * 10 ^ 14 * (1 / natScale) ^ 2)
    (by rw [abs_of_nonneg y0]; linarith))).2
  refine le_trans h ?_
  nlinarith
theorem scale_ok (T : Tails) : Scale scale := by
  have a := lift_lo T
  have b := lift_hi T
  have c := base_pos
  refine ⟨mul_pos c (lt_of_lt_of_le one_pos a), ?_⟩
  have e : (1 + 1 / 2 ^ 15) / (natScale * (1 - exp (-(769 ^ 4 / natScale)))) = (1 + 1 / 2 ^ 15) * base := div_eq_mul_one_div _ _
  rw [e, scale]
  generalize lift = x at a b ⊢
  nlinarith

theorem exp_far : exp (-3.1) ≤ 1 / 20 := by
  have h := sum_le_exp_of_nonneg (x := 3.1) (by norm_num) 8
  rw [exp_neg, one_div]
  refine inv_anti₀ (by norm_num) (le_trans ?_ h)
  norm_num [sum_range_succ, Nat.factorial]
theorem weights_lo {o : ℕ → ℝ} (h : ∀ j < 2688, |o j - j * tau| ≤ 2 / 10 ^ 10) {n : ℕ} (hn : 2319 ≤ n) :
    700 ≤ ∑ j ∈ range n, exp (-o j) := by
  have step : ∀ j ∈ range 2319, 0.999 * (0.998646 : ℝ) ^ j ≤ exp (-o j) := fun j hj => by
    have a := (abs_le.1 (h j (by have := mem_range.1 hj; omega))).2
    have b : (0.998646 : ℝ) ^ j ≤ exp (j * -tau) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-tau), tau_hi]) j
    calc _ ≤ exp (-(2 / 10 ^ 10)) * exp (j * -tau) :=
          mul_le_mul (by linarith [add_one_le_exp (-(2 / 10 ^ 10 : ℝ))]) b (by positivity) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have last : (0.998646 : ℝ) ^ 2319 ≤ 1 / 20 :=
    calc _ ≤ exp (-0.001354) ^ 2319 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-0.001354)]) _
      _ ≤ exp (-3.1) := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by norm_num)
      _ ≤ _ := exp_far
  have geo := mul_neg_geom_sum (0.998646 : ℝ) 2319
  have a := sum_le_sum step
  have b : ∑ j ∈ range 2319, exp (-o j) ≤ ∑ j ∈ range n, exp (-o j) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun _ _ _ => (exp_pos _).le
  rw [← mul_sum] at a
  generalize (0.998646 : ℝ) ^ 2319 = z at last geo
  generalize ∑ j ∈ range 2319, (0.998646 : ℝ) ^ j = y at a geo
  linarith
end Graupel.Proof.Head.Win
