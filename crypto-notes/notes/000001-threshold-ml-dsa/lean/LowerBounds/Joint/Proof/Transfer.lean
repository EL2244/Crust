import LowerBounds.Joint.Statement.Transfer

/-! # Rabin's oblivious transfer from a hidden uniform value -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

theorem pr_congr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {E E' : Ω → Prop} (h : ∀ ω, E ω ↔ E' ω) : pr w E = pr w E' := by
  rw [funext fun ω => propext (h ω)]

theorem pr_range {Ω V : Type*} [Fintype Ω] {w : Ω → ℝ} {v : Ω → V} {Y : Ω → ℕ} {n : ℕ} (h : HiddenUniform w v Y n)
    (a : V) (S : Finset ℕ) (hS : ∀ t ∈ S, t < n) :
    pr w (fun ω => v ω = a ∧ Y ω ∈ S) = S.card * (pr w (fun ω => v ω = a) / n) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun t ht => h.2 a t (hS t ht)]
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases e : v ω = a
  · simp [e]
  · simp [e]

theorem claimNonceGivesOT : ClaimNonceGivesOT := by
  intro Ω V₁ V₂ _ w q δ v₁ v₂ y₁ y₂ Y hq hY h₁ h₂ seen
  have e : ∀ x ω, seen x ω = Y ω + if x then δ else 0 := fun x ω => by
    have := h₁.1 ω
    simp only [seen]
    rw [add_right_comm, hY, ← Nat.cast_add, ZMod.val_cast_of_lt (by split_ifs <;> omega)]
  refine ⟨fun x ω => ?_, fun a o h1 h2 => ?_, fun x a => ?_⟩
  · have := h₁.1 ω
    rw [e]; cases x <;> simp <;> omega
  · rw [pr_congr w (E' := fun ω => v₂ ω = a ∧ Y ω = o) fun ω => by simp [e],
      pr_congr w (E := fun ω => v₂ ω = a ∧ seen true ω = o) (E' := fun ω => v₂ ω = a ∧ Y ω = o - δ) fun ω => by
        rw [e]; exact and_congr_right fun _ => by simp only [if_true]; omega,
      h₂.2 a o h2, h₂.2 a _ (by omega)]
  · rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · have : IsEmpty Ω := ⟨fun ω => by have := h₁.1 ω; omega⟩
      simp [pr]
    have d : (0 : ℝ) < δ := by exact_mod_cast hδ
    rw [pr_congr w (E' := fun ω => v₁ ω = a ∧ Y ω ∈ if x then Ico 0 δ else Ico δ (2 * δ)) fun ω => by
        rw [e]; exact and_congr_right fun _ => by cases x <;> simp <;> omega,
      pr_range h₁ a _ fun t ht => by cases x <;> simp at ht <;> omega]
    have : ((if x then Ico 0 δ else Ico δ (2 * δ)).card : ℝ) = δ := by
      cases x <;> simp [two_mul]
    rw [this]; push_cast; field_simp

theorem sum_mid (δ : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ range (2 * δ), (if δ ≤ t ∧ t < 2 * δ then 1 else 0) * g t = ∑ t ∈ range δ, g (t + δ) ∧
    ∑ t ∈ range (2 * δ), (if δ ≤ t + δ ∧ t + δ < 2 * δ then 1 else 0) * g (t + δ) = ∑ t ∈ range δ, g (t + δ) := by
  rw [two_mul, sum_range_add, sum_range_add]
  constructor
  · rw [sum_eq_zero fun t ht => by rw [if_neg (by have := mem_range.1 ht; omega), zero_mul], zero_add]
    exact sum_congr rfl fun t ht => by rw [if_pos (by have := mem_range.1 ht; omega), one_mul, add_comm]
  · rw [sum_eq_zero (s := range δ) (f := fun t => (if δ ≤ δ + t + δ ∧ δ + t + δ < δ + δ then 1 else 0) * g (δ + t + δ))
      fun t _ => by rw [if_neg (by omega), zero_mul], add_zero]
    exact sum_congr rfl fun t ht => by rw [if_pos (by have := mem_range.1 ht; omega), one_mul]

theorem claimNonceGivesOTTests : ClaimNonceGivesOTTests := by
  intro Ω V₁ V₂ _ w q δ v₁ v₂ y₁ y₂ Y hδ hq hY hlt seen mid
  have e : ∀ x ω, seen x ω = Y ω + if x then δ else 0 := fun x ω => by
    have := hlt ω
    simp only [seen]
    rw [add_right_comm, hY, ← Nat.cast_add, ZMod.val_cast_of_lt (by split_ifs <;> omega)]
  refine ⟨fun ψ => ?_, fun ψ' x => ?_⟩
  · simp only [e, gap, mid, if_true, Bool.false_eq_true, if_false, add_zero, (sum_mid δ _).1, (sum_mid δ _).2]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)
  · have d : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [e, gap, sum_div]
    congr 2
    refine sum_congr rfl fun ω _ => ?_
    have : ∑ t ∈ range (2 * δ), mid (t + if x then δ else 0) * ψ' (v₁ ω) = δ * ψ' (v₁ ω) := by
      cases x
      · simpa [mid] using (sum_mid δ fun _ => ψ' (v₁ ω)).1
      · simpa [mid] using (sum_mid δ fun _ => ψ' (v₁ ω)).2
    rw [← sum_div, this]; push_cast; field_simp

theorem claimProductGivesOT : ClaimProductGivesOT := by
  intro F _ _ _
  refine ⟨fun t m₀ m₁ x => by simp only [Triple.receiverSees, Triple.reply, Triple.senderSees, Triple.c₂]; ring,
    fun x x' s => ?_, fun m₀ m₁ m₀' m₁' x v e => ?_⟩
  · refine card_bij' (fun t _ => { t with b₂ := t.b₂ + (x' - x) }) (fun t _ => { t with b₂ := t.b₂ - (x' - x) })
      ?_ ?_ (by simp) (by simp) <;> intro t ht <;> simp only [mem_filter, mem_univ, true_and] at ht ⊢ <;>
      rw [← ht] <;> simp only [Triple.senderSees, Prod.mk.injEq, true_and] <;> ring
  · refine card_bij'
      (fun t _ => { t with a₁ := t.a₁ + (m₁' - m₀' - (m₁ - m₀)), c₁ := t.c₁ + (m₁' - m₀' - (m₁ - m₀)) * (t.b₁ + t.b₂) })
      (fun t _ => { t with a₁ := t.a₁ - (m₁' - m₀' - (m₁ - m₀)), c₁ := t.c₁ - (m₁' - m₀' - (m₁ - m₀)) * (t.b₁ + t.b₂) })
      ?_ ?_ (by simp) (by simp) <;> intro t ht <;> simp only [mem_filter, mem_univ, true_and] at ht ⊢ <;>
      rw [← ht] <;> simp only [Triple.receiverSees, Triple.reply, Triple.senderSees, Triple.c₂, Prod.mk.injEq, true_and]
    · exact ⟨by ring, by ring, by linear_combination -e⟩
    · exact ⟨by ring, by ring, by linear_combination e⟩

end LowerBounds.Joint
