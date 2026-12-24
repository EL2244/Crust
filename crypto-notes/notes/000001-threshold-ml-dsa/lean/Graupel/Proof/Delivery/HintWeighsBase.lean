import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: means over finite products, for the chance that one coefficient takes a hint -/
noncomputable section
namespace Graupel.Luck.Hint.Weighs
open Classical Finset Function
open scoped BigOperators
variable {α β Ω P : Type} [Fintype α] [Fintype β] [Fintype Ω] [Fintype P] {n : ℕ}

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem mean_pair (f : α × β → ℝ) : 𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← expect_product, univ_product_univ]
theorem mean_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : 𝔼 a, f a ≤ 𝔼 a, g a := expect_le_expect fun a _ => h a
theorem mean_swap (f : α → β → ℝ) : 𝔼 a, 𝔼 b, f a b = 𝔼 b, 𝔼 a, f a b := expect_comm ..
theorem mean_prod (g : Fin n → Ω → ℝ) : 𝔼 w : Fin n → Ω, ∏ i, g i (w i) = ∏ i, 𝔼 x, g i x := by
  simp only [expect_eq_sum_div_card, card_univ, prod_div_distrib, prod_const, Fintype.card_fin, Fintype.card_fun,
    prod_univ_sum, Fintype.piFinset_univ, Nat.cast_pow]

/-- If each coordinate lies at most a factor ρ above the uniform law, then n independent coordinates lie at most a factor
ρ ^ n above it. -/
theorem dominated {ρ : ℝ} (g : Fin n → Ω → P) (hg : ∀ i p, 𝔼 x, ind (g i x = p) ≤ ρ / Fintype.card P)
    (f : (Fin n → P) → ℝ) (hf : ∀ d, 0 ≤ f d) : 𝔼 w : Fin n → Ω, f (fun i => g i (w i)) ≤ ρ ^ n * 𝔼 d, f d := by
  have split (w : Fin n → Ω) : f (fun i => g i (w i)) = ∑ d, f d * ∏ i, ind (g i (w i) = d i) := by
    rw [sum_eq_single fun i => g i (w i)]
    · simp [ind]
    · intro d _ hd
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
      rw [prod_eq_zero (mem_univ i) (if_neg hi.symm), mul_zero]
    · simp
  simp only [split]
  rw [expect_sum_comm, expect_eq_sum_div_card (univ : Finset (Fin n → P)), ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_expect, mean_prod fun i x => ind (g i x = d i), card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm (ρ ^ n), mul_div_assoc,
    ← div_pow]
  refine mul_le_mul_of_nonneg_left ?_ (hf d)
  exact (prod_le_prod₀ (fun i _ => expect_nonneg fun _ _ => ind_nonneg _) fun i _ => hg i (d i)).trans_eq
    (by rw [prod_const, card_univ, Fintype.card_fin])

theorem mean_split (i : Fin (n + 1)) (F : (Fin (n + 1) → Ω) → ℝ) :
    𝔼 w, F w = 𝔼 x, 𝔼 w' : Fin n → Ω, F (i.insertNth x w') := by
  rw [← mean_pair fun z : Ω × (Fin n → Ω) => F (i.insertNth z.1 z.2)]
  exact (Fintype.expect_equiv (Fin.insertNthEquiv (fun _ => Ω) i) _ _ fun _ => rfl).symm

/-- The sum over the other coordinates is small with a chance that the distribution function bounds. -/
theorem one_out {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin (n + 1)) (g : Fin (n + 1) → Ω → P)
    (hg : ∀ j p, 𝔼 x, ind (g j x = p) ≤ ρ / Fintype.card P) (f : P → ℕ) (T : ℕ) (H : Ω → Prop) :
    𝔼 w : Fin (n + 1) → Ω, ind (∑ j, f (g j (w j)) ≤ T ∧ H (w i)) ≤
      ρ ^ n * 𝔼 x, cdf f n (T - f (g i x)) * ind (H x) := by
  rw [mean_split i, mul_expect]
  refine mean_mono fun x => ?_
  simp only [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases hx : H x
  · rw [show ind (H x) = 1 from if_pos hx, mul_one]
    refine le_trans (mean_mono fun w => ?_) (dominated (fun j => g (i.succAbove j)) (fun j => hg _)
      (fun d => ind (∑ j, f (d j) ≤ T - f (g i x))) fun _ => ind_nonneg _)
    unfold ind
    split_ifs with a b
    · exact le_rfl
    · exact absurd (Nat.le_sub_of_add_le ((add_comm _ _).trans_le a.1)) b
    all_goals norm_num
  · simp [ind, hx]

/-- A term that a symmetry of the space negates, while it keeps the rest, adds at most its square. -/
theorem mean_sq_sub [Nonempty α] (σ : α ≃ α) {X Y : α → ℝ} (hX : ∀ a, X (σ a) = X a) (hY : ∀ a, Y (σ a) = -Y a)
    (hb : ∀ a, |Y a| ≤ 256) : 𝔼 a, (X a - Y a) ^ 2 ≤ 𝔼 a, X a ^ 2 + 65536 := by
  have flip : 𝔼 a, (X a + Y a) ^ 2 = 𝔼 a, (X a - Y a) ^ 2 :=
    Fintype.expect_equiv σ _ _ fun a => by rw [hX, hY, sub_neg_eq_add]
  have sum : 𝔼 a, ((X a + Y a) ^ 2 + (X a - Y a) ^ 2) ≤ 𝔼 a, (2 * X a ^ 2 + 131072) :=
    mean_mono fun a => by nlinarith [abs_le.1 (hb a)]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const, flip] at sum
  linarith
end Graupel.Luck.Hint.Weighs
