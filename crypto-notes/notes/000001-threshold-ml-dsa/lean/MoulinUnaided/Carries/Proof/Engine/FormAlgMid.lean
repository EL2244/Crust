import Moulin.Proof.Engine.FormAlgMid
import MoulinUnaided.Carries.Proof.Engine.FormMidAid
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}
attribute [local irreducible] cen pos upload co poly onCo strand uncell cell near

theorem term_form (h : Read D j a m R) (g : Fin 2 → O) (pm : Fin 192 → O) {p : Fin 192} (hp : p ∈ D.pairs) :
    let x := a.sec j
    D.term j (fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p + pm p) p =
      D.term j (fun p => big D R (cross R a.b + g) p + wp D R p + (cr D R a.n + pm - cr D R (res D x)) p) p := by
  intro x
  refine term_congr D j ?_
  have h1 : (cr D R a.n + pm - cr D R (res D x)) p = pm p + cr D R (D.phase x) p := by
    rw [← cr_phase D R a]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h3 := J_own h g hp
  beta_reduce
  rw [h1, cong_iff_red]
  simp only [map_add, map_sub] at h3 ⊢
  linear_combination h3
theorem slots_form (h : Read D j a m R) (g : Fin 2 → O) (u : Fin 192 → Cell → Fq) (pm : Fin 192 → O) :
    let x := a.sec j; let val := D.values (shares D x) R; let hp := cr D R a.n + pm - cr D R (res D x)
    let X := D.term j fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p + pm p
    let X' := D.term j fun p => big D R (cross R a.b + g) p + wp D R p + hp p
    (fun p => if p ∈ D.pairs then cell (X p - pm p + ow D x p) else u p) = fun p c => val (.inr (p, c)) -
      (if p ∈ D.pairs then cell (wp D R p + hp p - X' p) else ((fun p c => val (.inr (p, c))) - u) p) c := by
  intro x val hp X X'
  funext p c
  split_ifs with hm
  · have h1 : hp p = pm p + cr D R (D.phase x) p := by
      rw [← cr_phase D R a]; simp only [hp, Pi.add_apply, Pi.sub_apply]; ring
    rw [show X p = X' p from term_form h g pm hm, h1, show val (.inr (p, c)) = _ from values_pair D x R p c, dot_total D x R hm]
    simp only [cell_add, cell_sub]; ring
  · simp only [Pi.sub_apply, sub_sub_cancel]
end Moulin.Engine.Hiding
