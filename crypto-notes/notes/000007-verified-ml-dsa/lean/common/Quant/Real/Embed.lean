import Quant.Real.Cplx
/-! A rational algorithm as a complex one, and the unit matrix. -/
namespace Skel.QL
open Skel Skel.Q Sig Sig.Real Lean.Grind Classical
variable {X Y : Type} {R : Reg X Y} {Q A α : Type}

theorem rsum_zero {ι : Type} : ∀ u : List ι, rsum u (fun _ => 0) = 0
  | [] => rfl
  | _ :: u => by simp only [rsum, rsum_zero u]; grind
theorem appC_real (P : R.B → R.B → ℝ) (v : VC R) : appC P (fun _ _ => 0) v = (appR R P v.1, appR R P v.2) := by
  have z : ∀ w b, appR R (fun _ _ => 0) w b = 0 := fun w b => (rsum_congr fun _ _ => by grind).trans (rsum_zero _)
  exact Prod.ext (funext fun b => by simp only [appC, z]; grind) (funext fun b => by simp only [appC, z]; grind)
noncomputable def toComplex : QP R Q A α → CP R Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => toComplex (k a)
  | .coin d k => .coin d fun b => toComplex (k b)
  | .meas I k => .meas ⟨I.l, fun o => upM (I.M o), fun _ _ _ => 0, fun v => by
      have a := valid_real I v.1
      have b := valid_real I v.2
      have c := rsum_lin 1 1 (fun o => nrmR R (appR R (upM (I.M o)) v.1)) (fun o => nrmR R (appR R (upM (I.M o)) v.2)) I.l
      simp only [appC_real, nrmC, Semiring.one_mul] at c ⊢
      grind⟩ fun o => toComplex (k o)
  | .qry ov k => .qry ov (toComplex k)
noncomputable def unit (R : Reg X Y) : R.B → R.B → ℝ := fun b c => if b = c then 1 else 0
end Skel.QL
