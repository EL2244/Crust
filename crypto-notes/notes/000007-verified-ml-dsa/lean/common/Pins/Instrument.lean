import Quant.Real.Cplx
/-! A rational instrument as a complex one. -/
namespace MlDsa.Witness
open Skel Skel.Q Skel.QL Sig Sig.Real Lean.Grind
variable {X Y β : Type} {R : Reg X Y}

theorem sum_zero {ι : Type} : ∀ u : List ι, rsum u (fun _ => 0) = 0
  | [] => rfl
  | _ :: u => by simp only [rsum, sum_zero u]; grind
noncomputable def complex (I : Ins R β) : InsC R β := ⟨I.l, fun o => upM (I.M o), fun _ _ _ => 0, fun v => by
  have z : ∀ w b, appR R (fun _ _ => 0) w b = 0 := fun w b => (rsum_congr fun _ _ => by grind).trans (sum_zero _)
  have e : ∀ P, appC P (fun _ _ => 0) v = (appR R P v.1, appR R P v.2) := fun P =>
    Prod.ext (funext fun b => by simp only [appC, z]; grind) (funext fun b => by simp only [appC, z]; grind)
  have a := valid_real I v.1
  have b := valid_real I v.2
  have c := rsum_lin 1 1 (fun o => nrmR R (appR R (upM (I.M o)) v.1)) (fun o => nrmR R (appR R (upM (I.M o)) v.2)) I.l
  simp only [e, nrmC, Semiring.one_mul] at c ⊢
  grind⟩
end MlDsa.Witness
