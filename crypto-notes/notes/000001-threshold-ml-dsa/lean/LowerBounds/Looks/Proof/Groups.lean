import LowerBounds.Looks.Proof.Counts
/-! # The bound on groups -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T h : ℕ} {K : Numbers} {ρ : ℝ}
  {n : Finset (Fin N) × Finset (Fin N) → E}

theorem inner_copies (hn : K.Drawn h ρ n) {A B : Finset (Finset (Fin N) × Finset (Fin N))} (hA : A ⊆ K.copies N h)
    (hB : B ⊆ K.copies N h) (v w : Finset (Fin N) × Finset (Fin N) → ℝ) :
    ⟪∑ c ∈ A, v c • n c, ∑ c ∈ B, w c • n c⟫_ℝ = ∑ c ∈ B with c ∈ A, v c * w c * (K.α #c.1 * ρ ^ 2) := by
  rw [inner_sum, sum_filter]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_inner, sum_congr rfl fun c' hc' => by rw [real_inner_smul_left, real_inner_smul_right, hn c' (hA hc') c (hB hc)]]
  simp only [mul_ite, mul_zero, sum_ite_eq']
  split_ifs
  · ring
  · rfl

/-- The variance of a weighted sum of the copies at any family of places. -/
theorem norm_places (h1 : 1 ≤ h) (hn : K.Drawn h ρ n) {pl : ℕ → Finset ℕ} (hpl : ∀ z ∈ Icc 1 K.top, pl z ⊆ Icc 1 z)
    {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) :
    ‖∑ c ∈ K.copies N h with i ∈ c.2 ∧ #(c.1 ∩ S.1) ∈ pl #c.1, K.γ #c.1 #(c.1 ∩ S.1) • n c‖ ^ 2 =
      ρ ^ 2 * ∑ z ∈ Icc 1 K.top, K.α z * ∑ j ∈ pl z, many N T h z j * K.γ z j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_copies hn (filter_subset _ _) (filter_subset _ _), filter_true_of_mem fun _ c => c,
    sum_all h1 hpl hi fun z j => K.γ z j * K.γ z j * (K.α z * ρ ^ 2)]
  simp only [mul_sum]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring

theorem norm_rest (h1 : 1 ≤ h) (hn : K.Drawn h ρ n) {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) :
    ‖K.rest h n S i‖ ^ 2 = ρ ^ 2 * ∑ z ∈ Icc 1 K.top, K.α z * ∑ j ∈ places h z, many N T h z j * K.γ z j ^ 2 :=
  norm_places h1 hn (fun _ => places_subset) hi

theorem form_eq (N T h z : ℕ) (g : ℕ → ℝ) : ∑ t ∈ levels N T, ∑ t' ∈ levels N T, g t * gram N T h z t t' * g t' =
    ∑ j ∈ places h z, (∑ t ∈ levels N T, g t * (t * inner N T h z j t)) ^ 2 / (many N T h z j * (N - T + 1).choose z * ω h z) := by
  simp only [gram, mul_sum, sum_mul, sq, sum_div]
  rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => by ring

theorem ω_pos {z : ℕ} (hz : 1 ≤ z) : 0 < ω h z := by
  unfold ω
  split_ifs
  exacts [one_pos, Nat.div_pos (Nat.gcd_le_left _ hz) (Nat.gcd_pos_of_pos_left _ hz)]

theorem inner_zero {z j t : ℕ} (ht : t ∈ levels N T) (h0 : many N T h z j = 0) : inner N T h z j t = 0 := by
  have a := (mem_Icc.1 ht).1
  have b := (mem_Icc.1 ht).2.trans (min_le_left _ _)
  simp only [many, inner, Nat.mul_eq_zero, Nat.choose_eq_zero_iff] at *
  omega

theorem groups_holds : ClaimGroups := fun E _ _ N T h K ρ Λ g n S i h1 hΛ hn hB hi hg => by
  obtain ⟨top, hα, hB⟩ := hB
  have hf : ∀ z ∈ Icc 1 K.top, 0 ≤ K.α z * ∑ j ∈ places h z, many N T h z j * K.γ z j ^ 2 := fun z hz =>
    mul_nonneg (hα z hz).le (sum_nonneg fun _ _ => by positivity)
  have hp : ∀ z ∈ Icc 1 K.top, 0 ≤ ((N - T + 1).choose z : ℝ) * ω h z / K.α z := fun z hz =>
    div_nonneg (by positivity) (hα z hz).le
  rw [norm_rest h1 hn hi]
  refine mul_le_mul_of_nonneg_left (last hΛ (sum_nonneg hf) (sum_nonneg hp) hB ?_) (sq_nonneg ρ)
  have e : ∑ t ∈ levels N T, g t * (1 - K.gap N T h t) =
      ∑ z ∈ Icc 1 K.top, ∑ j ∈ places h z, K.γ z j * ∑ t ∈ levels N T, g t * (t * inner N T h z j t) := by
    simp only [Numbers.gap, sub_sub_cancel, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
  rw [e]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ hf hp fun z hz => ?_
  have c1 : (0 : ℝ) < (N - T + 1).choose z := by exact_mod_cast Nat.choose_pos ((mem_Icc.1 hz).2.trans top)
  have c2 : (0 : ℝ) < ω h z := by exact_mod_cast ω_pos (mem_Icc.1 hz).1
  have c3 := (hα z hz).ne'
  have key := sum_sq_le_sum_mul_sum_of_sq_le_mul (places h z)
    (r := fun j => K.γ z j * ∑ t ∈ levels N T, g t * (t * inner N T h z j t))
    (f := fun j => many N T h z j * K.γ z j ^ 2 * ((N - T + 1).choose z * ω h z))
    (g := fun j => (∑ t ∈ levels N T, g t * (t * inner N T h z j t)) ^ 2 / (many N T h z j * (N - T + 1).choose z * ω h z))
    (fun _ _ => by positivity) (fun _ _ => by positivity) fun j _ => by
      by_cases h0 : many N T h z j = 0
      · rw [sum_eq_zero fun t ht => by rw [inner_zero ht h0]; simp]; simp
      · have : (many N T h z j : ℝ) ≠ 0 := by exact_mod_cast h0
        apply le_of_eq; field_simp
  rw [← form_eq, ← sum_mul] at key
  refine key.trans ((mul_le_of_le_one_right (mul_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)) (hg z hz)).trans ?_)
  apply le_of_eq; field_simp

theorem budget_holds : ClaimBudget := fun N T h K ρ δ c hρ hδ hc top hα hB => by
  have pos : ∀ z ∈ Icc 1 K.top, 0 < K.α z := fun z hz => (mul_pos_iff_of_pos_right (by positivity)).1 (hδ.trans_lt (hα z hz))
  refine ⟨top, pos, ?_⟩
  have a := mul_le_mul_of_nonneg_left hB (sq_nonneg ρ)
  rw [mul_one_div_cancel (by positivity), mul_add, mul_sum, ← mul_assoc, mul_sum] at a
  refine le_trans (add_le_add (sum_le_sum fun z hz => ?_) (sum_le_sum fun t _ => le_of_eq ?_)) a
  · have := pos z hz
    have := sub_pos.2 (hα z hz)
    rw [← mul_div_assoc, div_le_div_iff₀ (by assumption) (by assumption)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (N - T + 1).choose z * ω h z by positivity) hδ]
  · by_cases h0 : (t : ℝ) = 0
    · simp [h0]
    · field_simp

end LowerBounds.Looks
