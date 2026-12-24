import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Variance` at the constants of ML-DSA-87.
/-! # The three variances of the rows -/
noncomputable section
namespace Glaze.Game.Fixed
open Real
variable {ρ : Row} {x : Common.Pair} {κ : Fin 128 → ℤ}

theorem rows_var : ∀ ρ ∈ rows, 0 < ρ.T' ∧ 256 * ρ.T' < ρ.dev₁ ^ 2 ∧ (∀ d ∈ [ρ.dev₂, if ρ.dev₀ = 0 then ρ.dev₂ else ρ.dev₀], ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') < 12 * d ^ 2) ∧
    0 < ρ.D ∧ ρ.D ≤ 2520 ∧ ∀ b, let v := Spec.variance ρ b; let w := Spec.variance ρ 2
      1000 ^ 2 * v.2 ≤ v.1 ∧ v.1 ≤ 46958 ^ 2 * v.2 ∧ w.1 * v.2 ≤ v.1 * w.2 ∧ 100 * (v.1 * w.2) ≤ 3844 * (w.1 * v.2) := by decide +kernel

theorem variance_pos (h : ρ ∈ rows) (b : Fin 3) : 0 < (Spec.variance ρ b).1 ∧ 0 < (Spec.variance ρ b).2 := by
  obtain ⟨T, -, -, -, -, v⟩ := rows_var ρ h
  have p : 0 < (Spec.variance ρ b).2 := by rw [Spec.variance]; split_ifs <;> omega
  exact ⟨by have := (v b).1; omega, p⟩

theorem dev_root (h : ρ ∈ rows) (p : Fin 15) : (ρ.checked x κ).dev p = √((Spec.variance ρ (Spec.part ρ p)).1 / (Spec.variance ρ (Spec.part ρ p)).2) := by
  obtain ⟨T, v1, v2, -⟩ := rows_var ρ h
  have T : (0 : ℝ) < ρ.T' := by exact_mod_cast T
  have second (d : ℕ) (l : ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') < 12 * d ^ 2) :
      ρ.second d ^ 2 - 16 ^ 2 = (12 * d ^ 2 - ρ.T' * ρ.cell ^ 2 - 256 * (12 * ρ.T') : ℕ) / (12 * ρ.T' : ℕ) := by
    have v3 : (ρ.T' : ℝ) * ρ.cell ^ 2 ≤ 12 * d ^ 2 := by exact_mod_cast (Nat.le_add_right ..).trans l.le
    rw [Row.second, sq_sqrt (div_nonneg (sub_nonneg.2 v3) (by positivity)), Nat.sub_sub, Nat.cast_sub l.le]
    push_cast; field_simp; ring
  simp only [Row.checked, Spec.part]
  by_cases c : p.val < 7
  · simp only [c, if_true, Spec.variance, Row.dev]
    rw [sq_sqrt (by positivity), Nat.cast_sub v1.le]
    congr 1; push_cast; field_simp; ring
  by_cases c' : p.val = 7
  · by_cases z : ρ.dev₀ = 0 <;> simp only [c', Row.devZero, second _ (v2 _ (.tail _ (.head _)))] <;> simp [z, Spec.variance]
  · simp only [c, c', Row.dev, second _ (v2 _ (.head _))]; simp [Spec.variance]

theorem dev_eq (h : ρ ∈ rows) (p : Fin 15) : (ρ.checked x κ).dev p ^ 2 = (Spec.variance ρ (Spec.part ρ p)).1 / (Spec.variance ρ (Spec.part ρ p)).2 := by
  rw [dev_root h, sq_sqrt (by positivity)]

theorem dev_mem (h : ρ ∈ rows) : ∃ V : ℝ, 0 < V ∧ ∀ p, V ≤ (ρ.checked x κ).dev p ^ 2 ∧ (ρ.checked x κ).dev p ^ 2 ≤ 6.2 ^ 2 * V ∧
    1000 ≤ (ρ.checked x κ).dev p ∧ (ρ.checked x κ).dev p ≤ 46958 := by
  obtain ⟨-, -, -, -, -, v⟩ := rows_var ρ h
  have p1 (b) : (0 : ℝ) < (Spec.variance ρ b).1 := Nat.cast_pos.2 (variance_pos h b).1
  have p2 (b) : (0 : ℝ) < (Spec.variance ρ b).2 := Nat.cast_pos.2 (variance_pos h b).2
  refine ⟨_, div_pos (p1 2) (p2 2), fun p => ?_⟩
  obtain ⟨v1, v2, v3, v4⟩ := v (Spec.part ρ p)
  have v4 := (Nat.cast_le (α := ℝ)).2 v4
  rw [dev_eq h, dev_root h, div_le_div_iff₀ (p2 _) (p2 _), ← mul_div_assoc, div_le_div_iff₀ (p2 _) (p2 _), le_sqrt' (by norm_num), le_div_iff₀ (p2 _),
    sqrt_le_left (by norm_num), div_le_iff₀ (p2 _)]
  push_cast at v4
  exact ⟨by exact_mod_cast v3, by linarith, by exact_mod_cast v1, by exact_mod_cast v2⟩

end Glaze.Game.Fixed
