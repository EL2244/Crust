import LowerBounds.Timelock.Statement.Kem
/-! Heavy keys of a view. -/

namespace LowerBounds.Timelock.Views

open Finset
open scoped Classical

variable {Ω Pb : Type*} [Fintype Ω] [DecidableEq Pb]

noncomputable def Pw (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω, w ω * (if E ω then 1 else 0)

theorem Pw_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : Pw w E ≤ Pw w E' :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs with h1 h2 <;> simp_all) (hw ω)

theorem Pw_union {ι : Type*} (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Finset ι) (E : ι → Ω → Prop) :
    Pw w (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, Pw w (E i) := by
  unfold Pw; rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    exact (single_le_sum (f := fun i => if E i ω then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hi).trans_eq'
      (by simp [hE])
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem Pw_cover3 (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (E1 E2 E3 : Ω → Prop)
    (h : ∀ ω, E1 ω ∨ E2 ω ∨ E3 ω) : 1 ≤ Pw w E1 + Pw w E2 + Pw w E3 := by
  unfold Pw
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc (1 : ℝ) = ∑ ω, w ω := hw1.symm
    _ ≤ _ := sum_le_sum fun ω _ => by
      rw [← mul_add, ← mul_add]
      have : (1 : ℝ) ≤ (if E1 ω then 1 else 0) + (if E2 ω then 1 else 0) + (if E3 ω then 1 else 0) := by
        rcases h ω with h1 | h2 | h3
        · rw [if_pos h1]; split_ifs <;> norm_num
        · rw [if_pos h2]; split_ifs <;> norm_num
        · rw [if_pos h3]; split_ifs <;> norm_num
      nlinarith [hw ω]

noncomputable def heavy (w : Ω → ℝ) (Sg : Ω → Finset Pb) (L : Finset Pb) (γ : ℝ) (k : ℕ) : Finset Pb :=
  L.filter fun y => γ / k ≤ Pw w (fun ω => y ∈ Sg ω)

theorem nonheavy (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (Sg : Ω → Finset Pb) (L : Finset Pb) (hSg : ∀ ω, Sg ω ⊆ L)
    (γ : ℝ) (hγ : 0 ≤ γ) (k : ℕ) (hk : 0 < k) (hL : L.card ≤ k) :
    Pw w (fun ω => ¬ Sg ω ⊆ heavy w Sg L γ k) ≤ γ := by
  have h1 : Pw w (fun ω => ¬ Sg ω ⊆ heavy w Sg L γ k) ≤
      Pw w (fun ω => ∃ y ∈ L.filter (fun y => ¬ γ / k ≤ Pw w (fun ω => y ∈ Sg ω)), y ∈ Sg ω) := by
    refine Pw_mono w hw fun ω h => ?_
    rw [not_subset] at h
    obtain ⟨y, hy, hyh⟩ := h
    refine ⟨y, mem_filter.2 ⟨hSg ω hy, fun hc => hyh (mem_filter.2 ⟨hSg ω hy, hc⟩)⟩, hy⟩
  refine h1.trans ((Pw_union w hw _ _).trans ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc ∑ y ∈ L.filter (fun y => ¬ γ / k ≤ Pw w (fun ω => y ∈ Sg ω)), Pw w (fun ω => y ∈ Sg ω)
      ≤ ∑ _y ∈ L.filter (fun y => ¬ γ / k ≤ Pw w (fun ω => y ∈ Sg ω)), γ / k :=
        sum_le_sum fun y hy => le_of_lt (not_le.1 (mem_filter.1 hy).2)
    _ = (L.filter (fun y => ¬ γ / k ≤ Pw w (fun ω => y ∈ Sg ω))).card * (γ / k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ k * (γ / k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_filter_le _ _).trans hL
    _ = γ := by field_simp

theorem heavy_auth (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Sg : Ω → Finset Pb) (L : Finset Pb)
    (hSg : ∀ ω, Sg ω ⊆ L) (γ : ℝ) (hγ : 0 ≤ γ) (k : ℕ) (hk : 0 < k) (hL : L.card ≤ k)
    (auth : Finset Pb → Prop) (hmono : ∀ s t, s ⊆ t → auth s → auth t) (succ : Ω → Prop) (ε η : ℝ)
    (hε : Pw w (fun ω => ¬ succ ω) ≤ ε) (hη : Pw w (fun ω => succ ω ∧ ¬ auth (Sg ω)) ≤ η) :
    1 - ε - η - γ ≤ (if auth (heavy w Sg L γ k) then 1 else 0) := by
  split_ifs with ha
  ·
    have h0 : 0 ≤ Pw w (fun ω => ¬ succ ω) := sum_nonneg fun ω _ => mul_nonneg (hw ω) (by split_ifs <;> norm_num)
    have h0' : 0 ≤ Pw w (fun ω => succ ω ∧ ¬ auth (Sg ω)) :=
      sum_nonneg fun ω _ => mul_nonneg (hw ω) (by split_ifs <;> norm_num)
    linarith
  ·
    have hcov := Pw_cover3 w hw hw1 (fun ω => ¬ succ ω) (fun ω => succ ω ∧ ¬ auth (Sg ω))
      (fun ω => ¬ Sg ω ⊆ heavy w Sg L γ k) (fun ω => by
        by_cases hs : succ ω
        · by_cases hau : auth (Sg ω)
          · exact Or.inr (Or.inr fun hsub => ha (hmono _ _ hsub hau))
          · exact Or.inr (Or.inl ⟨hs, hau⟩)
        · exact Or.inl hs)
    have hnh := nonheavy w hw Sg L hSg γ hγ k hk hL
    linarith

end LowerBounds.Timelock.Views
