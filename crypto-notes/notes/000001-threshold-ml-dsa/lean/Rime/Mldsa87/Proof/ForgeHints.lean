import Rime.Mldsa87.Model.Verifier
open Common
namespace Rime.Mldsa87.Strong
open Classical Finset Shared.Games
theorem marks_le (b first last : ℕ → ℕ) (f : ∀ i, first (i + 1) = last i) (t : ∀ i < 8, first i ≤ last i ∧ last i ≤ 75) :
    #{c : Fin (8 * 256) | ∃ j, first c.divNat ≤ j ∧ j < last c.divNat ∧ b j = c.modNat} ≤ 75 := by
  have up (d i : ℕ) (h : i + d + 1 < 8) : last i ≤ first (i + d + 1) := by
    induction d with
    | zero => exact (f i).ge
    | succ d ih => have := t (i + d + 1) (by omega); have := f (i + d + 1); have := ih (by omega); rw [← add_assoc]; omega
  let g (c : Fin (8 * 256)) : ℕ := if h : ∃ j, first c.divNat ≤ j ∧ j < last c.divNat ∧ b j = c.modNat then h.choose else 0
  have e (c : Fin (8 * 256)) (h : ∃ j, first c.divNat ≤ j ∧ j < last c.divNat ∧ b j = c.modNat) :
      first c.divNat ≤ g c ∧ g c < last c.divNat ∧ b (g c) = c.modNat := by simp only [g, dif_pos h]; exact h.choose_spec
  refine (card_le_card_of_injOn (t := range 75) g (fun c h => ?_) fun c h c' h' x => ?_).trans (card_range 75).le
  · have := e c (mem_filter.1 h).2; have := t _ c.divNat.2
    exact mem_coe.2 (mem_range.2 (by omega))
  · obtain ⟨a₁, a₂, a₃⟩ := e c (mem_filter.1 h).2
    obtain ⟨b₁, b₂, b₃⟩ := e c' (mem_filter.1 h').2
    have u := c.divNat.2; have u' := c'.divNat.2
    have d : c.divNat = c'.divNat := by
      rcases lt_trichotomy c.divNat.val c'.divNat.val with l | l | l
      · obtain ⟨d, k⟩ := Nat.exists_eq_add_of_lt l; have := up d _ (k ▸ u'); rw [← k] at this; omega
      · exact Fin.ext l
      · obtain ⟨d, k⟩ := Nat.exists_eq_add_of_lt l; have := up d _ (k ▸ u); rw [← k] at this; omega
    have m : c.modNat = c'.modNat := Fin.ext (by rw [← a₃, ← b₃, x])
    exact finProdFinEquiv.symm.injective (Prod.ext d m)
theorem unpackH_le {y : Bytes} {h : Vec 8 Bool} (e : unpackH y = some h) : #{c | h c} ≤ 75 := by
  unfold unpackH at e
  dsimp only at e
  split_ifs at e with t
  obtain rfl := Option.some.inj e
  refine le_trans (card_le_card fun c hc => ?_) (marks_le (fun j => (y.getD j 0).val)
    (fun i => if i = 0 then 0 else (y.getD (75 + (i - 1)) 0).val) (fun i => (y.getD (75 + i) 0).val) (fun _ => rfl) t.1)
  exact mem_filter.2 ⟨mem_univ _, of_decide_eq_true (mem_filter.1 hc).2⟩
theorem hints_le {y : Bytes} {s : Sig} (e : sigDecode y = some s) : #{c | s.h c} ≤ 75 := by
  (rewrite [sigDecode_fun] at e; beta_reduce at e)
  split_ifs at e
  obtain ⟨h, a, rfl⟩ := Option.map_eq_some_iff.1 e
  exact unpackH_le a
end Rime.Mldsa87.Strong
