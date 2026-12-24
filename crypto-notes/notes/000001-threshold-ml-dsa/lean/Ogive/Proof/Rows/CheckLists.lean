import Ogive.Proof.Rows.CheckReal
/-! # The lists of the program bound the laws of one, two and three counts -/
set_option exponentiation.threshold 1000
noncomputable section
namespace Ogive.Ints
open Common Real
open scoped ENNReal
open Three (Line)

theorem sum_succ (ρ : Row) (h : ℕ) : Sum (ρ.normalCount 1) (ρ.normalCount h) (ρ.normalCount (h + 1)) := fun F => by
  simp only [Row.normalCount, each, mean_map', mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
theorem ratio_pos (ρ : Row) : 0 < ρ.ϱ := exp_pos _
theorem step_pos (ρ : Row) : 0 < ρ.u₁ := div_pos (log_pos one_lt_two) (by positivity)
theorem ratio_le (ρ : Row) : ρ.ϱ ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (step_pos ρ).le)
theorem inv_ratio_le (ρ : Row) {R : ℕ} (h : 2 * 2 ^ (64 * 2 ^ ρ.g) ≤ R ^ 2 ^ ρ.g) : ρ.ϱ⁻¹ ≤ R / 2 ^ 64 := by
  refine le_of_pow_le_pow_left₀ (n := 2 ^ ρ.g) (by positivity) (by positivity) ?_
  have e : ρ.ϱ⁻¹ ^ 2 ^ ρ.g = 2 := by
    rw [Row.ϱ, ← exp_neg, neg_neg, ← exp_nat_mul, Row.u₁]; push_cast
    rw [mul_div_cancel₀ _ (by positivity), exp_log two_pos]
  rw [e, div_pow, ← pow_mul, le_div_iff₀ (by positivity)]; exact_mod_cast h
theorem Holds.le {x : ℕ × ℕ} {y : ℝ≥0∞} (hy : y ≠ ⊤) (h : Holds x y.toReal) (e : x.2 ≤ 280) :
    .ofReal (1 / 2 ^ 280) * (x.1 * 2 ^ (280 - x.2) - x.1 : ℕ) ≤ y ∧ y ≤ .ofReal (1 / 2 ^ 280) * ((x.1 + 2) * 2 ^ (280 - x.2) + x.1 : ℕ) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le e
  have p : (2 : ℝ) ^ 280 = 2 ^ x.2 * 2 ^ v := by rw [← pow_add, ← hv]
  rw [show 280 - x.2 = v by omega, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_iff_le_toReal hy, ← ENNReal.toReal_le_toReal hy ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), p]
  have a : ((x.1 * 2 ^ v - x.1 : ℕ) : ℝ) ≤ x.1 * 2 ^ v := by exact_mod_cast Nat.sub_le _ _
  have b : (x.1 + 2) * 2 ^ v ≤ (((x.1 + 2) * 2 ^ v + x.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  exact ⟨le_trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by field_simp)) h.1,
    h.2.trans (le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left b (by positivity)))⟩

/-- What the lists of a table give. -/
structure Lists (ρ : Row) (a : ℤ) (one two three under : List ℕ) : Prop where
  one : Above ρ.ϱ (ρ.normalCount 1) one a (.ofReal (1 / 2 ^ 280)) 27 (.ofReal (1 / 2 ^ 220))
  two : Above ρ.ϱ (ρ.normalCount 2) two (a + a) (.ofReal (1 / 2 ^ 560)) 27 (.ofReal (1 / 2 ^ 220))
  three : Above ρ.ϱ (ρ.normalCount 3) three (a + (a + a)) (.ofReal (1 / 2 ^ 840)) 27 (.ofReal (1 / 2 ^ 220))
  under : Below (ρ.normalCount 3) under (a + (a + a)) (.ofReal (1 / 2 ^ 840))
theorem lists {ρ : Row} {t : Table} {R A : ℕ} (T : Tabled ρ t) (first : t.first = -A) (wide : A ≤ t.masses.length)
    (e : ∀ x ∈ t.masses, x.2 ≤ 280) (hR : ρ.ϱ⁻¹ ≤ R / 2 ^ 64) (size : dotN (fun j => 2 ^ 65 + lack R A j) (highs t) 0 0 ≤ 3 * 2 ^ 344) :
    Lists ρ t.first (highs t) (convL (highs t) (highs t)) (convL (convL (highs t) (highs t)) (highs t))
      (convL (convL (lows t) (lows t)) (lows t)) := by
  have h0 := ratio_pos ρ; have h1 := ratio_le ρ
  have both (i) (h : i < t.masses.length) := (T.1 i h).le (PMF.apply_ne_top _ _) (e _ (List.getElem_mem h))
  have len : (highs t).length = t.masses.length := List.length_map _
  have u2 : ENNReal.ofReal (1 / 2 ^ 280) * .ofReal (1 / 2 ^ 280) = .ofReal (1 / 2 ^ 560) := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div, ← pow_add]
  have u3 : ENNReal.ofReal (1 / 2 ^ 280) * .ofReal (1 / 2 ^ 560) = .ofReal (1 / 2 ^ 840) := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div, ← pow_add]
  have b1 : Below (ρ.normalCount 1) (lows t) t.first (.ofReal (1 / 2 ^ 280)) := .one fun i h => by
    simpa only [lows, List.getElem_map] using (both i (by simpa [lows] using h)).1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0∞, ε = 1 / 2 ^ 230 := ⟨_, rfl⟩
  have ε1 : ε ≤ 1 := by rw [hε, one_div]; exact ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)
  have ε2 : 1024 * ε = .ofReal (1 / 2 ^ 220) := by
    rw [hε, show (1 / 2 ^ 220 : ℝ) = 1024 * (1 / 2 ^ 230) by norm_num, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two]; simp
  have a1 : Above ρ.ϱ (ρ.normalCount 1) (highs t) t.first (.ofReal (1 / 2 ^ 280)) 3 (4 * ε) := by
    refine .one h0 h1 (by omega) (by omega) (fun i h => ?_) (hε ▸ T.2.1) (by rw [hε, len]; exact T.2.2) ?_
    · simpa only [highs, List.getElem_map] using (both i (len ▸ h)).2
    · refine (dot_le (F := fun n => 1 + ρ.ϱ ^ n) (c := 1 / 2 ^ 64) (g := fun j => 2 ^ 65 + lack R A j) (i := 0) (by positivity) (by positivity)
        fun j => ?_).trans ?_
      · have := (le_max_left _ _).trans (surplus_le_lack h0 h1 hR A j)
        rw [first, zero_add, neg_add_eq_sub]; push_cast; linarith
      · have : (dotN (fun j => 2 ^ 65 + lack R A j) (highs t) 0 0 : ℝ) ≤ 3 * 2 ^ 344 := by exact_mod_cast size
        generalize (dotN (fun j => 2 ^ 65 + lack R A j) (highs t) 0 0 : ℝ) = N at this ⊢
        exact (ENNReal.ofReal_le_ofReal (show _ ≤ (3 : ℝ) by linarith only [this])).trans_eq (by simp)
  have a2 := (u2 ▸ a1.conv h0 a1 (sum_succ ρ 1)).mono (s' := 9) (δ' := 40 * ε) (by norm_num)
    (by calc _ ≤ 4 * ε * 3 + 4 * ε * (3 + 4 * 1) := by gcongr
          _ = _ := by ring)
  have a3 := (u3 ▸ a1.conv h0 a2 (sum_succ ρ 2)).mono (s' := 27) (δ' := 316 * ε) (by norm_num)
    (by calc _ ≤ 40 * ε * 3 + 4 * ε * (9 + 40 * 1) := by gcongr
          _ = _ := by ring)
  exact ⟨a1.mono (by norm_num) (by rw [← ε2]; gcongr; norm_num), a2.mono (by norm_num) (by rw [← ε2]; gcongr; norm_num),
    a3.mono le_rfl (by rw [← ε2]; gcongr; norm_num), u3 ▸ b1.conv (u2 ▸ b1.conv b1 (sum_succ ρ 1)) (sum_succ ρ 2)⟩
end Ogive.Ints
