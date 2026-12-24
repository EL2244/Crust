import Quant.Q.Bridge
import Orc.GenHideB
/-! The value pv of a program on a table: swapped with an expectation, and taken across a map of its result. -/
namespace MlDsa.Quant.Sd
open Skel Skel.Dist Skel.Q Classical
open Cover (Rets subst)
variable {C A O X L Y S S' α β γ I : Type}

theorem pv_E (h : X → Y) (d : Dist γ) (f : α → γ → Rat) (P : Prog X Y α) :
    pv h (fun a => d.E (f a)) P = d.E fun c => pv h (fun a => f a c) P := by
  induction P with
  | ret a => rfl
  | ask x k ih => exact ih _
  | coin e k ih => simp only [pv, ih]; exact E_comm _ _ _
theorem pv_map (h : X → Y) (g : β → Rat) (P : Prog X Y α) (f : α → β) : pv h g (P.map f) = pv h (fun a => g (f a)) P :=
  pv_bind h g P _
end MlDsa.Quant.Sd
