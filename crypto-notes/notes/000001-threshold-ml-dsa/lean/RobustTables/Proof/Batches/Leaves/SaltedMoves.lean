import RobustTables.Proof.Batches.Leaves.SaltedFixed

/-! # Salted leaves: on fixed cells the time at which a salt is read does not matter -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical OnFixed
open MoulinCores (coupled_maps)
open scoped ENNReal
namespace Moving
variable {I S M A D Z : Type} {V : Z → Type} [Fintype D] [Nonempty D] (g : (c : Z ⊕ I) → Two V (fun _ => S) c) (val : I → A → M)

/-- The stores agree but for the salts, and the late host holds the true salt of each message that was taken. -/
structure Rel (G : I → Phase A) (u : Store I S M D × Set I × List (I × S)) (e : Store I S M D) : Prop where
  (leaf : e.leaf = u.1.leaf) (set : e.set = u.1.set) (table : e.table = u.1.table)
  formed : ∀ i, G i = .taken → e.formed i = (saltAt g i, (u.1.formed i).2)
theorem step (x : Op I S M A ⊕ Z) (G : I → Phase A) (u : Store I S M D × Set I × List (I × S)) (e : Store I S M D) (m : May x G) (h : Rel g G u e) :
    Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Rel g (next x G) r.2 r'.2) 1 0 (hiddenAt g val x u) (hostAt g val true x e) := by
  obtain ⟨e', K, l⟩ := u
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h
  dsimp only at a₁ a₂ a₃ a₄
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [hiddenAt, hostAt, a₂]
    cases e'.set z with
    | none =>
      simp only [Option.elim, lookAt, PMF.map_comp, a₃]
      exact coupled_maps _ fun r _ => .inr ⟨rfl, a₁, a₂, rfl, a₄⟩
    | some d => exact Coupled.pure (.inr ⟨rfl, a₁, a₂, a₃, a₄⟩)
  · refine Coupled.pure (.inr ⟨rfl, a₁, a₂, a₃, fun j t => a₄ j ?_⟩)
    by_cases c : j = i
    · subst c; simp only [next, update_self] at t; cases t
    · simpa only [next, update_of_ne c] using t
  · refine coupled_maps _ fun d _ => .inr ⟨rfl, congrArg (update · i d) a₁, a₂, a₃, fun j t => a₄ j ?_⟩
    by_cases c : j = i
    · subst c
      obtain ⟨a, m⟩ := m
      simp only [next, update_self, m, Phase.root] at t; cases t
    · simpa only [next, update_of_ne c] using t
  · refine Coupled.pure (.inr ⟨rfl, a₁, a₂, a₃, fun j t => ?_⟩)
    by_cases c : j = i
    · subst c; simp only [formAt, if_true, update_self]
    · simp only [formAt, if_true, update_of_ne c]
      exact a₄ j (by simpa only [next, update_of_ne c] using t)
  · have f := a₄ i m
    refine Coupled.pure (.inr ⟨f.symm, a₁, ?_, a₃, a₄⟩)
    simp only [if_true, f, a₁, a₂]
  · exact Coupled.pure (.inr ⟨rfl, a₁, a₂, a₃, a₄⟩)
end Moving

theorem moves : Moves := by
  intro I S M A D Z V _ _ _ _ _ ν code e q plain h₁ h₂ o g
  obtain ⟨val, h⟩ := gives_exists g plain
  rw [fixed_second h, fixed_onCells h, mean_map]
  simpa only [or_false] using Orderly.run (Bad := fun _ => False) (Moving.step g val) (fun _ _ b => b.elim) o
    (s := (e, ∅, [])) (t := e) ⟨rfl, rfl, rfl, nofun⟩

end RobustTables.Batch.Leaves
