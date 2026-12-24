import Graupel.Keygen.Checks.Statement
/-! # The chance of one claim

A linear functional that is not 0 takes each value on the same number of points, p^(m-1) of p^m. A claim on ciphertexts
composes two such functionals: the weights of the groups on the values β · d_b. -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical Common Finset
open scoped ENNReal
variable {α β : Type}

theorem mean_mono {d : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : mean d f ≤ mean d g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _
theorem mean_add (d : PMF α) (f g : α → ℝ≥0∞) : mean d (fun a => f a + g a) = mean d f + mean d g := by
  unfold mean; simp only [mul_add]; exact ENNReal.tsum_add
theorem mean_const (d : PMF α) (c : ℝ≥0∞) : mean d (fun _ => c) = c := by
  unfold mean; rw [ENNReal.tsum_mul_right, d.tsum_coe, one_mul]
theorem odds_le_one (d : PMF α) (E : α → Prop) : odds d E ≤ 1 :=
  (mean_mono fun a => by split_ifs <;> simp).trans (mean_const d 1).le
theorem odds_mono {d : PMF α} {E F : α → Prop} (h : ∀ a, E a → F a) : odds d E ≤ odds d F :=
  mean_mono fun a => by
    by_cases hE : E a
    · rw [if_pos hE, if_pos (h a hE)]
    · rw [if_neg hE]; exact zero_le
theorem odds_or (d : PMF α) (E F : α → Prop) : odds d (fun a => E a ∨ F a) ≤ odds d E + odds d F := by
  unfold odds; rw [← mean_add]
  exact mean_mono fun a => by by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]
theorem odds_false (d : PMF α) {E : α → Prop} (h : ∀ a, ¬ E a) : odds d E = 0 := by
  unfold odds mean; simp [h]

/-- A uniform pair is a pair of independent uniform values. -/
theorem mean_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → ℝ≥0∞) :
    mean (unif (α × β)) f = mean (unif α) fun a => mean (unif β) fun b => f (a, b) := by
  unfold mean
  simp only [tsum_fintype, unif, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  simp only [mul_assoc]
theorem mean_prod' [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → ℝ≥0∞) :
    mean (unif (α × β)) f = mean (unif β) fun b => mean (unif α) fun a => f (a, b) := by
  unfold mean
  simp only [tsum_fintype, unif, PMF.uniformOfFintype_apply, Fintype.sum_prod_type_right, Finset.mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card α : ℝ≥0∞), ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  simp only [mul_assoc]
/-- An event on a uniform pair whose chance is at most e for each value of the first part has chance at most e. -/
theorem odds_prod_le [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {E : α × β → Prop} {e : ℝ≥0∞}
    (h : ∀ a, odds (unif β) (fun b => E (a, b)) ≤ e) : odds (unif (α × β)) E ≤ e := by
  unfold odds; rw [mean_prod]; exact (mean_mono h).trans (mean_const _ e).le
theorem odds_prod_le' [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {E : α × β → Prop} {e : ℝ≥0∞}
    (h : ∀ b, odds (unif α) (fun a => E (a, b)) ≤ e) : odds (unif (α × β)) E ≤ e := by
  unfold odds; rw [mean_prod']; exact (mean_mono h).trans (mean_const _ e).le

/-- The chance of an event under a uniform law is the share of the points where it holds. -/
theorem odds_unif [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] :
    odds (unif α) E = (#{a | E a} : ℝ≥0∞) / Fintype.card α := by
  unfold odds mean
  rw [tsum_fintype]
  simp only [unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Independent events on the coordinates of a uniform family: the chances multiply. -/
theorem odds_all {J : Type} [Fintype J] {C : J → Type} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    (E : ∀ j, C j → Prop) : odds (unif (∀ j, C j)) (fun c => ∀ j, E j (c j)) = ∏ j, odds (unif (C j)) (E j) := by
  simp only [odds_unif]
  have h : (univ.filter fun c : ∀ j, C j => ∀ j, E j (c j)) = Fintype.piFinset fun j => univ.filter (E j) := by
    ext c; simp
  rw [h, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
  simp only [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))]

/-- An event on the coordinate j₀ alone has the chance that it has under the uniform law on that coordinate. -/
theorem odds_some {J : Type} [Fintype J] {C : J → Type} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] (j₀ : J)
    (E : C j₀ → Prop) : odds (unif (∀ j, C j)) (fun c => E (c j₀)) = odds (unif (C j₀)) E := by
  have h := odds_all (C := C) fun j x => ∀ h : j = j₀, E (h ▸ x)
  rw [Finset.prod_eq_single j₀ (fun j _ hj => ?_) (by simp)] at h
  · convert h using 2
    · ext c; exact ⟨fun e j hj => by subst hj; exact e, fun e => e j₀ rfl⟩
    · ext c; exact ⟨fun e _ => e, fun e => e rfl⟩
  · unfold odds; simp only [hj, IsEmpty.forall_iff, if_true]; exact mean_const _ 1

variable {p : ℕ} [hp : Fact p.Prime]

/-- Translating by a vector u shifts the value of the functional by u · v. -/
theorem fiber_card_eq {ι : Type} [Fintype ι] (v : ι → ZMod p) (τ τ' : ZMod p) (u : ι → ZMod p)
    (hu : ∑ i, u i * v i = τ' - τ) :
    #{β : ι → ZMod p | ∑ i, β i * v i = τ} = #{β : ι → ZMod p | ∑ i, β i * v i = τ'} := by
  refine Finset.card_bij (fun β _ => β + u) (fun β hβ => ?_) (fun _ _ _ _ h => add_right_cancel h) (fun β hβ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hβ, hu]; ring
  · refine ⟨β - u, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hβ, hu]; ring

/-- A functional that is not 0 takes each value on a share 1/p of the points. -/
theorem fiber_card {ι : Type} [Fintype ι] (v : ι → ZMod p) (hv : v ≠ 0) (τ : ZMod p) :
    #{β : ι → ZMod p | ∑ i, β i * v i = τ} * p = Fintype.card (ι → ZMod p) := by
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  have heq : ∀ τ', #{β : ι → ZMod p | ∑ i, β i * v i = τ} = #{β : ι → ZMod p | ∑ i, β i * v i = τ'} :=
    fun τ' => fiber_card_eq v τ τ' (Pi.single i0 ((τ' - τ) / v i0)) (by
      rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
      simp [div_mul_cancel₀ _ hi0])
  have htot : ∑ τ' : ZMod p, #{β : ι → ZMod p | ∑ i, β i * v i = τ'} = Fintype.card (ι → ZMod p) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun β : ι → ZMod p => ∑ i, β i * v i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp
  rw [← htot, Finset.sum_congr rfl fun τ' _ => (heq τ').symm, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, mul_comm]

theorem line {ι : Type} [Fintype ι] (v : ι → ZMod p) (hv : v ≠ 0) (τ : ZMod p) :
    odds (unif (ι → ZMod p)) (fun β => ∑ i, β i * v i = τ) = 1 / p := by
  rw [odds_unif]
  have h := fiber_card v hv τ
  have hS : (#{β : ι → ZMod p | ∑ i, β i * v i = τ} : ℝ≥0∞) ≠ 0 := by
    intro h0; rw [Nat.cast_eq_zero] at h0; rw [h0, zero_mul] at h
    exact Fintype.card_ne_zero h.symm
  rw [← h, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hS) (Or.inl (by simp)),
    mul_comm _ (p : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hS (by simp), mul_one, one_div]

/-- Given β, the claim passes with chance 1/p if β · d_b is not 0 for some b, and that fails with chance 1/p at most. -/
theorem row {γ ι : Type} [Fintype γ] [Fintype ι] (d : γ → ι → ZMod p) (hd : d ≠ 0) (τ : ZMod p) :
    odds (unif ((γ → ZMod p) × (ι → ZMod p))) (fun c => ∑ b, c.1 b * ∑ r, c.2 r * d b r = τ) ≤ 2 / p := by
  obtain ⟨b₀, hb⟩ : ∃ b, d b ≠ 0 := by by_contra h; push Not at h; exact hd (funext h)
  calc _ ≤ odds (unif ((γ → ZMod p) × (ι → ZMod p))) (fun c => (∑ r, c.2 r * d b₀ r = 0) ∨
          ((∑ r, c.2 r * d b₀ r ≠ 0) ∧ ∑ b, c.1 b * ∑ r, c.2 r * d b r = τ)) :=
        odds_mono fun c h => (Classical.em _).imp id fun h' => ⟨h', h⟩
    _ ≤ 1 / p + 1 / p := (odds_or _ _ _).trans (add_le_add
        (odds_prod_le fun _ => (line (d b₀) hb 0).le)
        (odds_prod_le' fun β => by
          by_cases h0 : ∑ r, β r * d b₀ r = 0
          · rw [odds_false _ fun a h => h.1 h0]; exact zero_le
          · exact (odds_mono fun a h => h.2).trans
              (line (fun b => ∑ r, β r * d b r) (fun h => h0 (congrFun h b₀)) τ).le))
    _ = 2 / p := by rw [← ENNReal.add_div]; norm_num
end Graupel.Keygen.Checks
