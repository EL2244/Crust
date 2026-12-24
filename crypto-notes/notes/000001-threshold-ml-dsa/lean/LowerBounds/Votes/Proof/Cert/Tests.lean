import LowerBounds.Votes.Proof.Cert.AdversaryRun
import LowerBounds.Votes.Proof.Cert.Couple
/-! A wrong test seldom matches a pin. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O] {m : ℕ}
variable {W : World Ω Party S X Pub m}

theorem card_fix {P : Type} [Fintype P] [DecidableEq P] (x0 : P) (y0 : Y) :
    ((univ.filter fun F : P → Y => F x0 = y0).card : ℝ) * Fintype.card Y = Fintype.card (P → Y) := by
  have heq : ∀ y1 : Y, (univ.filter fun F : P → Y => F x0 = y1).card = (univ.filter fun F : P → Y => F x0 = y0).card := by
    intro y1
    let σ := Equiv.swap y0 y1
    let φ : (P → Y) ≃ (P → Y) :=
      { toFun := fun F => Function.update F x0 (σ (F x0))
        invFun := fun F => Function.update F x0 (σ (F x0))
        left_inv := fun F => by
          funext z; by_cases hz : z = x0
          · subst hz; simp [σ]
          · simp [hz]
        right_inv := fun F => by
          funext z; by_cases hz : z = x0
          · subst hz; simp [σ]
          · simp [hz] }
    apply card_equiv φ
    intro F
    simp only [mem_filter, mem_univ, true_and, φ, Equiv.coe_fn_mk, Function.update_self, σ]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have htot : ∑ y1 : Y, (univ.filter fun F : P → Y => F x0 = y1).card = Fintype.card (P → Y) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun F : P → Y => F x0) (t := univ) (fun _ _ => mem_univ _)]
  rw [← htot]; simp only [heq, sum_const, card_univ, smul_eq_mul]; push_cast; ring

theorem fp_count {θ : ℝ} (ω : Ω) (p : Fin m → Y) : ∀ (n : ℕ) (E : Finset Ω), E.card = n →
    ((univ.filter fun F : Pt m X O → Y => W.fp θ ω p F E).card : ℝ) * Fintype.card Y ≤
      (W.greedy θ E ω).1 * Fintype.card (Pt m X O → Y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    cases hc : W.cand θ E with
    | some q =>
      have hsub : (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F E) ⊆
          (univ.filter fun F : Pt m X O → Y => F (.inl q) = p q.1) ∪
            (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.cstep θ E ω)) := by
        intro F hF
        simp only [mem_filter, mem_univ, true_and, mem_union] at hF ⊢
        rcases (W.fp_some hc).1 hF with h | h
        · exact Or.inl h.2
        · exact Or.inr h
      have h1 := card_le_card hsub
      have h2 := card_union_le (univ.filter fun F : Pt m X O → Y => F (.inl q) = p q.1)
        (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.cstep θ E ω))
      have h3 : ((univ.filter fun F : Pt m X O → Y => F (.inl q) = p q.1).card : ℝ) * Fintype.card Y =
          Fintype.card (Pt m X O → Y) := by
        convert card_fix (Y := Y) (P := Pt m X O) (.inl q) (p q.1) using 4
      have h4 := ih _ (hE ▸ W.cstep_lt hc ω) _ rfl
      rw [W.greedy_some hc]
      have hY : (0:ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
      have h5 : ((univ.filter fun F : Pt m X O → Y => W.fp θ ω p F E).card : ℝ) ≤
          (univ.filter fun F : Pt m X O → Y => F (.inl q) = p q.1).card +
            (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.cstep θ E ω)).card := by
        exact_mod_cast h1.trans h2
      push_cast
      have h6 := mul_le_mul_of_nonneg_right h5 hY
      rw [add_mul, h3] at h6
      linarith
    | none =>
      cases hf : W.firstU E with
      | some a =>
        have e : (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F E) =
            univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.addSt E (W.own a) ω) := by
          ext F; simp only [mem_filter, mem_univ, true_and]; exact W.fp_state hc hf
        rw [e, W.greedy_state hc hf]
        exact ih _ (hE ▸ W.addSt_lt (W.firstU_some hf).1 ω) _ rfl
      | none =>
        have e : (univ.filter fun F : Pt m X O → Y => W.fp θ ω p F E) = ∅ := by
          ext F; simpa using W.fp_stop (ω := ω) (p := p) (F := F) hc hf
        rw [e, W.greedy_stop hc hf]; simp

def rp (W : World Ω Party S X Pub m) (ω : Ω) : (Fin m → Y) × (Pt m X O → Y) ≃ (Pt m X O → Y) × (Fin m → Y) where
  toFun u := (gOf W ω u.1 u.2, fun a => u.2 (.inl (a, W.x a ω)))
  invFun v := (fun a => v.1 (.inl (a, W.x a ω)), fun pt => match pt with
    | .inl (a, x) => if W.x a ω = x then v.2 a else v.1 (.inl (a, x))
    | .inr o => v.1 (.inr o))
  left_inv u := by
    obtain ⟨p, F⟩ := u
    refine Prod.ext ?_ ?_
    · funext a; simp [gOf]
    · funext pt
      rcases pt with ⟨a, x⟩ | o
      · simp only [gOf]; split_ifs with h
        · subst h; rfl
        · rfl
      · rfl
  right_inv v := by
    obtain ⟨G, q⟩ := v
    refine Prod.ext ?_ ?_
    · funext pt
      rcases pt with ⟨a, x⟩ | o
      · simp only [gOf]; split_ifs with h
        · subst h; rfl
        · simp [h]
      · rfl
    · funext a; simp

theorem card_rp (ω : Ω) (P : (Pt m X O → Y) → Prop) [DecidablePred P] :
    ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => P (gOf W ω u.1 u.2)).card : ℝ) =
      Fintype.card (Fin m → Y) * (univ.filter P).card := by
  have h1 : (univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => P (gOf W ω u.1 u.2)).card =
      (univ.filter fun v : (Pt m X O → Y) × (Fin m → Y) => P v.1).card :=
    card_equiv (rp W ω) (fun u => by simp [rp])
  have h2 : (univ.filter fun v : (Pt m X O → Y) × (Fin m → Y) => P v.1) = (univ.filter P) ×ˢ univ := by
    ext v; simp
  rw [h1, h2, card_product, card_univ]; push_cast; ring

end
end LowerBounds.Votes.Cert
