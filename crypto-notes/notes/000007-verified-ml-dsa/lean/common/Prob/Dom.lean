import Prob.Base
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist

/-- Order infinity: P ≤ F · Q on every nonnegative function (the max-ratio is at most F). -/
def Dom {α : Type} (F : Rat) (P Q : Dist α) : Prop :=
  ∀ g : α → Rat, (∀ x, 0 ≤ g x) → P.E g ≤ F * Q.E g

def DomBad {α : Type} (F δ : Rat) (P Q : Dist α) : Prop :=
  ∀ g : α → Rat, Test g → P.E g ≤ F * Q.E g + δ

namespace Dom
variable {α β : Type} {P P' Q Q' S : Dist α}

theorem of_eqv (h : Eqv P Q) : Dom 1 P Q := fun g _ => by rw [h g]; simp

theorem restrict (P : Dist α) (p : α → Bool) : Dom 1 (P.restrict p) P := fun g hg => by
  rw [E_restrict, Rat.one_mul]
  exact P.E_mono (fun x => by split; exact Rat.le_refl; exact hg x)

end Dom

theorem domBad_of_restrict {α : Type} {F : Rat} {P Q : Dist α} (bad : α → Bool)
    (h : Dom F (P.restrict (fun x => !bad x)) Q) : DomBad F (P.Pr bad) P Q := by
  intro g hg
  have h1 := h g (fun x => (hg x).1)
  rw [E_restrict] at h1
  have h2 : P.E g ≤ P.E (fun x => (if (!bad x) then g x else 0) + ind (bad x)) :=
    P.E_mono (fun x => by have := hg x; cases bad x <;> simp <;> grind)
  rw [E_add] at h2
  unfold Pr; grind

end Skel
