import LargeTables.Statement.Vault

/-! # Shares that are put right -/
noncomputable section
namespace LargeTables
open Common Finset Function Classical
open MoulinTables (Name Row Short)
variable {p : Profile}

theorem completed_sum {H : Finset p.Party} (h : H.Nonempty) (t a) : ∑ j ∈ H, completed H t a j = t := by
  rw [← add_sum_erase H _ (H.min'_mem h), completed, if_pos (coe_min' h).symm, sum_congr rfl fun l hl => ?_, sub_add_cancel]
  rw [completed, if_neg fun e => (mem_erase.1 hl).1 (WithTop.coe_injective (e.symm.trans (coe_min' h).symm))]
theorem completed_same {H : Finset p.Party} {t a} (h : ∑ j ∈ H, a j = t) (j) : completed H t a j = a j := by
  rw [completed]; split_ifs with e
  · rw [← h, ← add_sum_erase H _ (mem_of_min e), add_sub_cancel_right]
  · rfl
theorem Split.fixed_sums (h : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (s : Split p) (a : Name) : (s.fixed C a).Sums C a := by
  have w (i) : (p.wide a i \ C).Nonempty := sdiff_nonempty.2 fun s => by
    have := card_le_card s; have := (h.panels a).1 i; have := h.sizes.2.1; omega
  have n (i) : (p.narrow a i \ C).Nonempty := sdiff_nonempty.2 fun s => by
    have := card_le_card s; have := (h.panels a).2 i; have := h.sizes.2.2; omega
  exact fun X => ⟨fun i => completed_sum (w i) _ _, fun i => completed_sum (n i) _ _⟩
theorem Split.fixed_same {C : Finset p.Party} {s : Split p} {a : Name} (h : s.Sums C a) : s.fixed C a = s := by
  have e1 : (s.fixed C a).share₁ = s.share₁ := by funext X j i; exact completed_same ((h X).1 i) j
  have e2 : (s.fixed C a).share₂ = s.share₂ := by funext X j i; exact completed_same ((h X).2 i) j
  cases s; simp only [Split.fixed] at e1 e2 ⊢; rw [e1, e2]

end LargeTables
