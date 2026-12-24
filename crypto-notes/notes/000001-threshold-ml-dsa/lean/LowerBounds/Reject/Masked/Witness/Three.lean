import LowerBounds.Reject.Masked.Statement
/-! # The chain at 2 of 3

Two parties sign and a third stands outside. The first level holds the two signers as coalitions, and the second adds the
outsider, who sees only the sum. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open Real Finset
open scoped InnerProductSpace

/-- The chain for 2 of 3, with equal pads `μ`. Coalitions 0 and 1 miss one signer each, and coalition 2 misses both. -/
def three {M : ℕ} (ψ : Fin 3 → Fin M → ℝ) (μ : ℝ) : Chain 2 M 1 (Fin 3) where
  miss := ![{0}, {1}, {0, 1}]
  lack := ψ
  block r i := if r = 0 then i.val else 0
  level := ![0, 0, 1]
  first := ![0, 1]
  pad _ := μ

/-- The shifts: the difference fits the two signers, and the sum fits all three coalitions. -/
def threeShift {M : ℕ} (ψ : Fin 3 → Fin M → ℝ) (μ γ : ℝ) (h : Fin 2) : EuclideanSpace ℝ (Fin M ⊕ Fin 3) :=
  ((if h = 0 then 1 else -1) / (2 * (1 + μ - γ))) • ((three ψ μ).padded 0 - (three ψ μ).padded 1) +
    (1 / (2 * (1 + μ + 2 * γ))) • ((three ψ μ).padded 0 + (three ψ μ).padded 1 + (three ψ μ).padded 2)

namespace Three
variable {M : ℕ} {ψ : Fin 3 → Fin M → ℝ} {μ γ : ℝ}

theorem ok {a : Fin M → ℝ} (hμ : 0 ≤ μ) (h1 : ∀ J, ψ J ⬝ᵥ ψ J = 1) (ha : ∀ J, a ⬝ᵥ ψ J = 1) : (three ψ μ).Ok a := by
  refine ⟨fun J => ⟨?_, ?_, ha J, (h1 J).le, hμ⟩, fun i j h => Fin.ext (by simpa [three] using h), ?_, ?_, ?_⟩
  · fin_cases J <;> simp [three]
  · fin_cases J <;> simp [three]
  · intro r r' h i j; fin_cases r <;> fin_cases r' <;> simp_all [three]
  · intro h; fin_cases h <;> rfl
  · intro J; fin_cases J <;> simp [three, Fin.exists_fin_two]

theorem gram (hμ : 0 ≤ μ) (h1 : ∀ J, ψ J ⬝ᵥ ψ J = 1) (h2 : ∀ J J', J ≠ J' → ψ J ⬝ᵥ ψ J' = γ) (J J' : Fin 3) :
    ⟪(three ψ μ).padded J, (three ψ μ).padded J'⟫_ℝ = if J = J' then 1 + μ else γ := by
  have e : ⟪(three ψ μ).padded J, (three ψ μ).padded J'⟫_ℝ = ψ J ⬝ᵥ ψ J' + if J = J' then μ else 0 := by
    simp only [Chain.padded, three, PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct,
      RCLike.inner_apply, conj_trivial]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · by_cases h : J = J'
      · subst h; simp [mul_self_sqrt hμ]
      · simp [h]
  rw [e]
  split_ifs with h
  · rw [h, h1]
  · rw [h2 _ _ h, add_zero]

theorem avg_zero (i j : Fin 2) : (three ψ μ).avg 0 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Chain.avg, three, Finset.filter_eq']
  decide

theorem avg_one (i j : Fin 2) : (three ψ μ).avg 1 i j = 1 / 2 := by simp [Chain.avg, three]

theorem avg_two (i j : Fin 2) : (three ψ μ).avg 2 i j = 0 := by simp [Chain.avg]

theorem mem_span {r : ℕ} {J : Fin 3} (h : ((three ψ μ).level J : ℕ) < r) : (three ψ μ).padded J ∈ (three ψ μ).span r :=
  Submodule.subset_span ⟨J, h, rfl⟩

theorem shift (hμ : 0 ≤ μ) (h1 : ∀ J, ψ J ⬝ᵥ ψ J = 1) (h2 : ∀ J J', J ≠ J' → ψ J ⬝ᵥ ψ J' = γ) (hγ : γ < 1)
    (hγ' : -1 / 2 < γ) : (three ψ μ).Shift (threeShift ψ μ γ) := by
  have a1 : 1 + μ - γ ≠ 0 := by linarith
  have a2 : 1 + μ + 2 * γ ≠ 0 := by linarith
  refine ⟨![fun h => ((if h = 0 then 1 else -1) / (2 * (1 + μ - γ))) • ((three ψ μ).padded 0 - (three ψ μ).padded 1),
    fun _ => (1 / (2 * (1 + μ + 2 * γ))) • ((three ψ μ).padded 0 + (three ψ μ).padded 1 + (three ψ μ).padded 2)],
    fun h => by rw [Fin.sum_univ_two]; rfl, Fin.forall_fin_two.2 ⟨fun h => ⟨?_, fun J hJ i hi => ?_⟩,
      fun h => ⟨?_, fun J hJ i hi => ?_⟩⟩⟩
  · exact Submodule.smul_mem _ _ (sub_mem (mem_span (by simp [three])) (mem_span (by simp [three])))
  · simp only [Matrix.cons_val_zero, inner_smul_right, inner_sub_right, gram hμ h1 h2, Fin.val_zero, zero_add, avg_zero,
      avg_one]
    fin_cases J <;> fin_cases h <;> fin_cases i <;> simp [three] at hJ hi ⊢ <;> field_simp <;> ring
  · exact Submodule.smul_mem _ _ (add_mem (add_mem (mem_span (by simp [three])) (mem_span (by simp [three])))
      (mem_span (by simp [three])))
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_right, inner_add_right, gram hμ h1 h2, Fin.val_one,
      Nat.reduceAdd, avg_one, avg_two]
    fin_cases J <;> simp <;> field_simp <;> ring

theorem value_eq (hμ : 0 ≤ μ) (h1 : ∀ J, ψ J ⬝ᵥ ψ J = 1) (h2 : ∀ J J', J ≠ J' → ψ J ⬝ᵥ ψ J' = γ) (hγ : γ < 1)
    (hγ' : -1 / 2 < γ) : value (threeShift ψ μ γ) = (1 / (1 + μ - γ) + 1.5 / (1 + μ + 2 * γ)) / 2 := by
  have a1 : 1 + μ - γ ≠ 0 := by linarith
  have a2 : 1 + μ + 2 * γ ≠ 0 := by linarith
  simp only [value, Fin.sum_univ_two, ← real_inner_self_eq_norm_sq, threeShift, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, gram hμ h1 h2]
  simp
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + μ - γ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + μ + 2 * γ := ⟨_, rfl⟩
  rw [← hA] at a1 ⊢
  rw [← hC] at a2 ⊢
  obtain rfl : μ = (2 * A + C) / 3 - 1 := by linarith
  obtain rfl : γ = (C - A) / 3 := by linarith
  field_simp
  ring

end Three

/-- **The case 2 of 3.** For vectors of length 1 with products `γ` and no pads, the chain has shifts of value
`(1 / (1 - γ) + 1.5 / (1 + 2 γ)) / 2`. This is at least 1.16, and at most 1.161 at `γ = 0.196`. -/
theorem example_three (M : ℕ) (ψ : Fin 3 → Fin M → ℝ) (a : Fin M → ℝ) (γ : ℝ) (h1 : ∀ J, ψ J ⬝ᵥ ψ J = 1)
    (h2 : ∀ J J', J ≠ J' → ψ J ⬝ᵥ ψ J' = γ) (ha : ∀ J, a ⬝ᵥ ψ J = 1) (hγ : γ < 1) (hγ' : -1 / 2 < γ) :
    (three ψ 0).Ok a ∧ (three ψ 0).Shift (threeShift ψ 0 γ) ∧
      value (threeShift ψ 0 γ) = (1 / (1 - γ) + 1.5 / (1 + 2 * γ)) / 2 ∧ 1.16 ≤ value (threeShift ψ 0 γ) ∧
      (γ = 0.196 → value (threeShift ψ 0 γ) ≤ 1.161) := by
  have e := Three.value_eq le_rfl h1 h2 hγ hγ'
  rw [add_zero] at e
  refine ⟨Three.ok le_rfl h1 ha, Three.shift le_rfl h1 h2 hγ hγ', e, ?_, fun h => by rw [e, h]; norm_num⟩
  have a1 : 0 < 1 - γ := by linarith
  have a2 : 0 < 1 + 2 * γ := by linarith
  rw [e, div_add_div _ _ a1.ne' a2.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (γ - 0.196)]

/-- Vectors as in `example_three` exist for each `γ` between 0 and 1. -/
theorem exists_three (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) : ∃ (ψ : Fin 3 → Fin 4 → ℝ) (a : Fin 4 → ℝ),
    (∀ J, ψ J ⬝ᵥ ψ J = 1) ∧ (∀ J J', J ≠ J' → ψ J ⬝ᵥ ψ J' = γ) ∧ ∀ J, a ⬝ᵥ ψ J = 1 := by
  have e1 := mul_self_sqrt (sub_pos.2 h1).le
  have e2 := mul_self_sqrt h0.le
  have e3 := (sqrt_pos.2 h0).ne'
  refine ⟨![![√(1 - γ), 0, 0, √γ], ![0, √(1 - γ), 0, √γ], ![0, 0, √(1 - γ), √γ]], ![0, 0, 0, (√γ)⁻¹], fun J => ?_,
    fun J J' h => ?_, fun J => ?_⟩
  · fin_cases J <;> simp [e1, e2]
  · fin_cases J <;> fin_cases J' <;> simp [e2] at h ⊢
  · fin_cases J <;> simp [e3]

end LowerBounds.Reject.Masked.Witness
