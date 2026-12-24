import Nunatak.Proof.Protocol.Couple.Law
import Common.Tools.Mean
/-! # Uniform draws in several steps, as one draw of a tuple -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Common

section
variable {α β γ δ X : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
  [Fintype δ] [Nonempty δ]

theorem unif_bind_two (f : α → β → PMF X) :
    (unif α).bind (fun a => (unif β).bind fun b => f a b) = (unif (α × β)).bind fun x => f x.1 x.2 := by
  rw [unif_prod, PMF.bind_bind]
  exact congrArg _ (funext fun a => by rw [PMF.bind_map]; rfl)

theorem unif_bind_three (f : α → β → γ → PMF X) :
    (unif α).bind (fun a => (unif β).bind fun b => (unif γ).bind fun c => f a b c) =
      (unif (α × β × γ)).bind fun x => f x.1 x.2.1 x.2.2 := by
  rw [unif_prod (α := α), PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_map, unif_bind_two]; rfl

theorem unif_bind_four (f : α → β → γ → δ → PMF X) :
    (unif α).bind (fun a => (unif β).bind fun b => (unif γ).bind fun c => (unif δ).bind fun d => f a b c d) =
      (unif (α × β × γ × δ)).bind fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [unif_prod (α := α), PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_map, unif_bind_three]; rfl

theorem unif_nest_pure (f : α → β → γ → X) :
    (unif α).bind (fun a => (unif β).bind fun b => (unif γ).bind fun c => PMF.pure (f a b c)) =
      (unif (α × β × γ × δ)).map fun x => f x.1 x.2.1 x.2.2.1 := by
  calc _ = (unif α).bind (fun a => (unif β).bind fun b => (unif γ).bind fun c =>
        (unif δ).bind fun _ => PMF.pure (f a b c)) := by simp only [PMF.bind_const]
    _ = _ := by rw [unif_bind_four]; exact PMF.bind_pure_comp _ _

theorem unif_nest_map (g : α → β → γ → δ → X) :
    (unif α).bind (fun a => (unif β).bind fun b => (unif γ).bind fun c => (unif δ).map (g a b c)) =
      (unif (α × β × γ × δ)).map fun x => g x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have e : ∀ a b c, (unif δ).map (g a b c) = (unif δ).bind fun d => PMF.pure (g a b c d) :=
    fun a b c => (PMF.bind_pure_comp _ _).symm
  simp only [e]
  rw [unif_bind_four]; exact PMF.bind_pure_comp _ _

/-- A draw that nothing reads. -/
theorem unif_bind_const (p : PMF X) : (unif α).bind (fun _ => p) = p := PMF.bind_const _ _

theorem bind_pure_eq_map {Y : Type} (p : PMF Y) (f : Y → X) : p.bind (fun y => PMF.pure (f y)) = p.map f :=
  PMF.bind_pure_comp f p

/-- Two laws that are maps of uniform draws related by a bijection can be coupled along any relation that the maps meet
at related draws. -/
theorem coupled_unif_equiv {Y Z : Type} {Rel : Y → Z → Prop} (φ : α ≃ β) (fL : α → Y) (fO : β → Z)
    (h : ∀ x, Rel (fL x) (fO (φ x))) : Coupled Rel 1 0 ((unif α).map fL) ((unif β).map fO) := by
  have e : (unif β).map fO = (unif α).map (fO ∘ φ) := by rw [← PMF.map_comp, unif_map_equiv]
  rw [e]
  exact Coupled.of_joint ((unif α).map fun x => (fL x, fO (φ x))) (by rw [PMF.map_comp]; rfl)
    (by rw [PMF.map_comp]; rfl) fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h x
end
end Nunatak.Protocol
