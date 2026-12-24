import Rime.Estimates.Proof.ShownKeepBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
open scoped ENNReal
attribute [local irreducible] accept steer
variable {ρ : Row} {W : World ρ.n}
variable {τ : Asks ρ W} {τ' : Asks' ρ W} {g : Group (Gs ρ W)} {l e l'}
theorem rel_same {α α' β : Type} {P : α → α' → Prop} {p p'} {f : β → Masked.Z ρ W α} {f' : β → Rest.Masked.Z ρ W α'} (n : NoDraw p)
    (n' : NoDraw p') (e : Hop.eval τ' p' = Hop.eval τ p) (h : ∀ v, v = Hop.eval τ p → Rel τ τ' P (f v) (f' v)) : Rel τ τ' P (p >>= f) (p' >>= f') :=
  rel_both n n' (by rw [e]; exact h _ rfl)
variable (h : Agree τ τ')
include h
omit h in
theorem sign_end {p : Fin ρ.K → Option Pick} {f : Fin ρ.K → Bool} {z : Fin ρ.K → Option (Vec 5 Fq)} {w : Fin ρ.K → Pick → Vec 5 Fq}
    (hf : ∀ m, p m = none → f m = false) (hz : ∀ m, z m = ((p m).filter fun _ => f m).map (w m)) :
    f = (fun m => (z m).isSome) ∧ (fun m : Fin ρ.K => ((p m).filter fun _ => f m).map fun x => (m.val, x.point)) =
      fun m => (z m).bind fun _ => (p m).map fun x => (m.val, x.point) := by
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩ <;> rw [hz] <;> rcases e : p m with _ | x
  · exact hf m e
  · cases f m <;> rfl
  · rfl
  · cases f m <;> rfl
end Rime.Estimates.Shown
