import Moulin.Live.Statement
/-! # The generating function of a source value and of a coordinate of a block -/
noncomputable section
namespace Moulin.Live
open Common Finset Real

/-- A sign is 1 or -1. -/
theorem sign_sq (b : Bool) : (sign b : ℝ) ^ 2 = 1 := by cases b <;> simp [sign]
/-- The two halves in a source value are exact: each weighted sum of signs is even. -/
theorem even_sum (w : Fin 14 → ℤ) (hw : Even (∑ k, w k)) (s : Fin 14 → Bool) : Even (∑ k, w k * sign (s k)) := by
  have h : ∀ k, Even (w k * sign (s k) - w k) := fun k => by
    cases s k <;> simp [sign] <;> first | exact ⟨-w k, by ring⟩ | exact ⟨0, by ring⟩
  have e : ∑ k, w k * sign (s k) = ∑ k, (w k * sign (s k) - w k) + ∑ k, w k := by rw [← sum_add_distrib]; simp
  rw [e]; exact (Finset.even_sum _ fun k _ => h k).add hw
theorem half_exact {a : ℤ} (h : Even a) : ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
  obtain ⟨b, rfl⟩ := h
  rw [show b + b = 2 * b by ring, Int.mul_ediv_cancel_left _ two_ne_zero]; push_cast; ring
/-- A source value is a sum of signed coefficients once its bits are fixed. -/
theorem value_eq (ω : Source) : (ω.value : ℝ) = ∑ k, coef (∑ k, if ω.2 k then 1 else 0) k * sign (ω.1 k) := by
  have hA : Even (∑ k, weightA k) := by decide
  have hB : Even (∑ k, weightB k) := by decide
  simp only [Source.value]
  push_cast
  rw [half_exact (even_sum _ hA _), half_exact (even_sum _ hB _)]
  simp only [coef]
  push_cast
  generalize (∑ x : Fin 7, if ω.2 x = true then (1 : ℝ) else 0) = n
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- The count of set bits. -/
def ones7 (b : Fin 7 → Bool) : ℕ := ∑ k, if b k then 1 else 0
theorem fiber_card (n : ℕ) (hn : n < 8) : #{b : Fin 7 → Bool | ones7 b = n} = Nat.choose 7 n := by
  interval_cases n <;> decide
theorem sum_ones (f : ℕ → ℝ) : ∑ b : Fin 7 → Bool, f (ones7 b) = ∑ n ∈ range 8, (Nat.choose 7 n : ℝ) * f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ones7) (t := range 8) (fun b _ => by
    rw [mem_range]; unfold ones7
    calc _ ≤ ∑ _k : Fin 7, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      _ < 8 := by simp)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.1 hb).2]), Finset.sum_const, nsmul_eq_mul,
    fiber_card n (mem_range.1 hn)]
/-- Signs with given coefficients: the generating function of their sum is a product of hyperbolic cosines. -/
theorem sum_signs (c : Fin 14 → ℝ) (l : ℝ) :
    ∑ s : Fin 14 → Bool, exp (l * ∑ k, c k * sign (s k)) ≤ 2 ^ 14 * exp (l ^ 2 * ∑ k, c k ^ 2 / 2) := by
  have e : ∀ s : Fin 14 → Bool, exp (l * ∑ k, c k * sign (s k)) = ∏ k, exp (l * c k * sign (s k)) := fun s => by
    rw [← exp_sum, mul_sum]; simp only [mul_assoc]
  simp only [e]
  rw [← Fintype.prod_sum (fun k (t : Bool) => exp (l * c k * sign t))]
  have h : ∀ k, ∑ t : Bool, exp (l * c k * sign t) ≤ 2 * exp ((l * c k) ^ 2 / 2) := fun k => by
    rw [Fintype.sum_bool]
    simp only [Moulin.sign, if_true, Bool.false_eq_true, if_false]
    push_cast
    have := cosh_le_exp_half_sq (l * c k)
    rw [cosh_eq] at this
    rw [mul_one, mul_neg_one]
    linarith
  calc ∏ k, ∑ t : Bool, exp (l * c k * sign t) ≤ ∏ k : Fin 14, 2 * exp ((l * c k) ^ 2 / 2) :=
        prod_le_prod₀ (fun k _ => sum_nonneg fun t _ => (exp_pos _).le) fun k _ => h k
    _ = 2 ^ 14 * exp (l ^ 2 * ∑ k, c k ^ 2 / 2) := by
        rw [prod_mul_distrib, ← exp_sum, prod_const, card_univ, Fintype.card_fin]
        congr 2; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
theorem sourceMgf_le : SourceMgf := fun l => by
  unfold sourceMgf sourceBound
  rw [Fintype.sum_prod_type_right]
  have h : ∀ b : Fin 7 → Bool, ∑ s : Fin 14 → Bool, exp (l * Source.value ((s, b) : Source)) ≤
      2 ^ 14 * exp (l ^ 2 * spreadAt (ones7 b) / 2) := fun b => by
    simp only [value_eq]
    have := sum_signs (coef (ones7 b)) l
    refine this.trans_eq ?_
    unfold spreadAt; congr 2; rw [mul_sum, mul_sum, sum_div]; exact sum_congr rfl fun k _ => by ring
  calc (∑ b : Fin 7 → Bool, ∑ s : Fin 14 → Bool, exp (l * Source.value ((s, b) : Source))) / 2 ^ 21
      ≤ (∑ b : Fin 7 → Bool, 2 ^ 14 * exp (l ^ 2 * spreadAt (ones7 b) / 2)) / 2 ^ 21 := by
        gcongr with b; exact h b
    _ = (∑ n ∈ range 8, (Nat.choose 7 n : ℝ) * exp (l ^ 2 * spreadAt n / 2)) / 128 := by
        rw [← mul_sum, sum_ones (fun n => exp (l ^ 2 * spreadAt n / 2))]
        ring
theorem sourceBound_sq {l l' : ℝ} (h : l' ^ 2 = l ^ 2) : sourceBound l' = sourceBound l := by
  unfold sourceBound; rw [h]
theorem mixer_sq' (r c : Fin 11264) : ((mixer r c : ℤ) : ℝ) ^ 2 = 1 := by
  have : mixer r c = 1 ∨ mixer r c = -1 := by
    unfold mixer paley
    split_ifs <;> simp
  rcases this with h | h <;> rw [h] <;> norm_num
theorem sum_source (l : ℝ) : ∑ ω : Source, exp (l * ω.value) ≤ 2 ^ 21 * sourceBound l := by
  have := sourceMgf_le l
  unfold sourceMgf at this
  rw [div_le_iff₀ (by positivity)] at this
  linarith
theorem mixedMgf_le : MixedMgf := fun g l => by
  unfold mixedMgf
  have hB : 0 ≤ sourceBound l := by unfold sourceBound; positivity
  have inner : ∀ σ : Fin 11264 → Bool, ∑ S : Fin 11264 → Source, exp (l * Block.mixed (σ, S) g) ≤
      (2 ^ 21 * sourceBound l) ^ 11264 := fun σ => by
    have e : ∀ S : Fin 11264 → Source, exp (l * Block.mixed (σ, S) g) =
        ∏ h, exp ((l * sign (σ g) * mixer g h) * (S h).value) := fun S => by
      rw [← exp_sum]; refine congrArg exp ?_
      rw [Block.mixed, Int.cast_mul, Int.cast_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun h _ => by rw [Int.cast_mul]; ring
    simp only [e]
    rw [← Fintype.prod_sum (fun h (ω : Source) => exp ((l * sign (σ g) * mixer g h) * ω.value))]
    calc ∏ h, ∑ ω : Source, exp ((l * sign (σ g) * mixer g h) * ω.value) ≤ ∏ _h : Fin 11264, 2 ^ 21 * sourceBound l :=
          prod_le_prod₀ (fun h _ => sum_nonneg fun _ _ => (exp_pos _).le) fun h _ => by
            refine (sum_source _).trans_eq ?_
            rw [sourceBound_sq]
            rw [mul_pow, mul_pow, sign_sq, mixer_sq']; ring
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hc : (0 : ℝ) < Fintype.card Block := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type, div_le_iff₀ hc]
  calc ∑ σ : Fin 11264 → Bool, ∑ S : Fin 11264 → Source, exp (l * Block.mixed (σ, S) g)
      ≤ ∑ _σ : Fin 11264 → Bool, (2 ^ 21 * sourceBound l) ^ 11264 := sum_le_sum fun σ _ => inner σ
    _ = sourceBound l ^ 11264 * Fintype.card Block := by
        have cs : Fintype.card Source = 2 ^ 21 := by simp [Source, Fintype.card_prod, Fintype.card_fun]
        have cb : Fintype.card Block = Fintype.card (Fin 11264 → Bool) * (2 ^ 21) ^ 11264 := by
          show Fintype.card ((Fin 11264 → Bool) × (Fin 11264 → Source)) = _
          rw [Fintype.card_prod, @Fintype.card_fun (Fin 11264) Source, Fintype.card_fin, cs]
        rw [sum_const, card_univ, nsmul_eq_mul, cb, Nat.cast_mul, Nat.cast_pow, mul_pow]
        push_cast
        ring
end Moulin.Live
