import Basic.Fields
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
namespace FinSum.Dep
open Lean.Grind

open Classical in
/-- A type that injects into a finite type is finite. -/
@[reducible] noncomputable def finOfInj {α β : Type} [FinT β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) : FinT α where
  elems := (univ β).filterMap fun b => if h : ∃ a, f a = b then some (Classical.choose h) else none
  nodup := List.Pairwise.filterMap _ (fun b b' hne a ha a' ha' e => by
    split at ha
    next h =>
      split at ha'
      next h' =>
        cases ha; cases ha'
        exact hne (by rw [← Classical.choose_spec h, e, Classical.choose_spec h'])
      next => cases ha'
    next => cases ha) nodup_univ
  complete := fun a => List.mem_filterMap.2 ⟨f a, mem_univ _, by
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    rw [dif_pos h, hf _ _ (Classical.choose_spec h)]⟩

instance {Run : Type} {X : Run → Type} [FinT Run] [∀ r, FinT (X r)] : FinT (Σ r, X r) where
  elems := (univ Run).flatMap fun r => (univ (X r)).map (Sigma.mk r)
  nodup := List.pairwise_flatMap.2 ⟨fun r _ => nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    List.Pairwise.imp (fun hne x hx y hy e => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hne (Sigma.mk.inj e).1) nodup_univ⟩
  complete := fun x => List.mem_flatMap.2 ⟨x.1, mem_univ _, List.mem_map.2 ⟨x.2, mem_univ _, rfl⟩⟩

/-- One space of randomness for each run, of its own size. -/
noncomputable instance (priority := low) {Run : Type} {X : Run → Type} [FinT Run] [∀ r, FinT (X r)] : FinT ((r : Run) → X r) :=
  haveI : Nonempty (Unit ⊕ Σ r, X r) := ⟨.inl ()⟩
  finOfInj (β := Run → Unit ⊕ Σ r, X r) (fun x r => .inr ⟨r, x r⟩) fun _ _ e =>
    funext fun r => eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrFun e r))).2

end FinSum.Dep
