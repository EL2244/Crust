import Prob.Pick
import Prob.First
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

section prod
variable {J Ev Cv : Type} [DecidableEq J]

theorem prodF_base (k : J → Dist Ev) (e₀ e₁ : J → Ev) (u : List J) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E G = (prodF k e₁ u).E (fun e => G (fun j => if j ∈ u then e j else e₀ j)) := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ (fun x => (ih _).trans (E_congr _ (fun e => ?_)))
    congr 1; funext j; unfold setAt
    by_cases a : j = i <;> simp [a]

theorem prodF_map (k : J → Dist Cv) (f : J → Cv → Ev) (c₀ : J → Cv) (u : List J)
    (G : (J → Ev) → Rat) :
    (prodF (fun j => (k j).map (f j)) (fun j => f j (c₀ j)) u).E G
      = (prodF k c₀ u).E (fun c => G (fun j => f j (c j))) := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ (fun x => (ih _).trans (E_congr _ (fun e => ?_)))
    congr 1; funext j; unfold setAt
    by_cases a : j = i
    · subst a; simp
    · simp [a]

end prod

end Skel
