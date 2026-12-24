import Twins.BudgetRows
import Twins.UniformFunction
import Twins.UnfoldingFromBudget
/-! Small consequences of the event bound. -/
open Classical Finset
namespace LazyTwins
theorem avg_preimage {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (F : A → B) (g : B → ℝ) {κ : ℝ} (h0 : 0 ≤ κ)
    (h1 : ∀ τ, g τ ≤ 1) (h : ∀ τ, (∀ x, F x ≠ τ) → g τ ≤ κ) : avg g ≤ κ + Fintype.card A / Fintype.card B := by
  refine (avg_mono (g := fun τ => κ + if τ ∈ univ.image F then 1 else 0) fun τ => ?_).trans ?_
  · split_ifs with i
    · linarith [h1 τ]
    · simpa using h τ fun x e => i (mem_image.2 ⟨x, mem_univ _, e⟩)
  · rw [avg_add, avg_const]
    unfold avg
    gcongr
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
    exact_mod_cast card_image_le
namespace Sys
variable {T : Ty} {S : Sys T} {D0 : L T} [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J}
  {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a Q : ℕ} {α : Type} {P : P T α}
theorem budget_end (R : S.RareRows fam p ε t εf a) (f : Free S.Ev D0) (b : S.Spent P D0 Q) :
    pr P D0 (fun E => ¬ (Free S.Ev E ∧ S.size E ≤ Q)) ≤ kapRows p ε t εf a Q :=
  (pr_mono fun r E x n g => n ⟨g, b r E x E List.suffix_rfl (g.suffix (List.tail_suffix E))⟩).trans (budget_bound_spent R f b)
end Sys
end LazyTwins
