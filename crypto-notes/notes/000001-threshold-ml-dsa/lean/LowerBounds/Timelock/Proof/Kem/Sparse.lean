import LowerBounds.Timelock.Statement.Kem
/-! Changing an oracle at points that a run never calls. -/

namespace LowerBounds.Timelock

open Finset

variable {K Pb O : Type*}

namespace Tree
theorem run_congr (Γ Γ' : K → Pb) : ∀ A : Tree K Pb O, (∀ x ∈ calls Γ A, Γ x = Γ' x) →
    run Γ A = run Γ' A ∧ calls Γ A = calls Γ' A
  | ret o, _ => ⟨rfl, rfl⟩
  | ask x k, h => by
    have hx : Γ x = Γ' x := h x (by simp [calls])
    have ih := run_congr Γ Γ' (k (Γ x)) fun y hy => h y (by simp [calls, hy])
    simp only [run, calls, ← hx]; exact ⟨ih.1, by rw [ih.2]⟩
end Tree

variable [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb]

def Ev {r : ℕ} (A : Tree K Pb (List Pb)) (ι : Fin r → ℕ) (ξ : Fin r → K) (Γ : K → Pb) : Prop :=
  ∀ j, ξ j ∉ Tree.calls Γ A ∧ (Tree.run Γ A)[ι j]? = some (Γ (ξ j))

noncomputable def upd {r : ℕ} (ξ : Fin r → K) (Γ : K → Pb) (v : Fin r → Pb) : K → Pb :=
  fun x => if h : ∃ j, ξ j = x then v h.choose else Γ x

theorem upd_apply {r : ℕ} (ξ : Fin r → K) (hξ : Function.Injective ξ) (Γ : K → Pb) (v : Fin r → Pb) (j : Fin r) :
    upd ξ Γ v (ξ j) = v j := by
  have h : ∃ j', ξ j' = ξ j := ⟨j, rfl⟩
  simp only [upd, dif_pos h]; congr 1; exact hξ h.choose_spec

theorem upd_off {r : ℕ} (ξ : Fin r → K) (Γ : K → Pb) (v : Fin r → Pb) (x : K) (hx : ∀ j, ξ j ≠ x) :
    upd ξ Γ v x = Γ x := by
  simp only [upd, dif_neg (not_exists.2 hx)]

open scoped Classical in
theorem card_event {r : ℕ} (A : Tree K Pb (List Pb)) (ι : Fin r → ℕ) (ξ : Fin r → K) (hξ : Function.Injective ξ) :
    (univ.filter (Ev A ι ξ)).card * Fintype.card Pb ^ r ≤ Fintype.card Pb ^ Fintype.card K := by
  have h1 : ((univ.filter (Ev A ι ξ)) ×ˢ (univ : Finset (Fin r → Pb))).card ≤ (univ : Finset (K → Pb)).card := by
    refine card_le_card_of_injOn (fun q => upd ξ q.1 q.2) (fun _ _ => mem_univ _) ?_
    rintro ⟨Γ, v⟩ hq ⟨Γ', v'⟩ hq' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hq hq'
    have hv : v = v' := funext fun j => by
      have := congrFun he (ξ j); simp only at this; rwa [upd_apply ξ hξ, upd_apply ξ hξ] at this
    subst hv
    have hoff : ∀ x, (∀ j, ξ j ≠ x) → Γ x = Γ' x := fun x hx => by
      have := congrFun he x; simp only at this; rwa [upd_off ξ _ _ x hx, upd_off ξ _ _ x hx] at this
    have hagree : ∀ x ∈ Tree.calls Γ A, Γ x = Γ' x := fun x hx =>
      hoff x fun j e => (hq.1 j).1 (e ▸ hx)
    have hrun := Tree.run_congr Γ Γ' A hagree
    have hon : ∀ j, Γ (ξ j) = Γ' (ξ j) := fun j => by
      have e1 := (hq.1 j).2
      have e2 := (hq'.1 j).2
      rw [← hrun.1, e1] at e2
      exact Option.some_injective _ e2
    have : Γ = Γ' := funext fun x => by
      by_cases hx : ∃ j, ξ j = x
      · obtain ⟨j, rfl⟩ := hx; exact hon j
      · exact hoff x (not_exists.1 hx)
    rw [this]
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, card_univ, Fintype.card_fun] at h1
  exact h1

end LowerBounds.Timelock
