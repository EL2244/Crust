import Frm.SelDef
import Frm.PreGameAbs
import Frm.RunMain
namespace Frm.Pre
open Skel Comp
variable {Pt Pk Pp In I V Ch HX HY Sg A C : Type} (S : Sel Pk Pp In I V Ch HX HY) (P : Pol Pt) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) (vf : SPb Pt Pk Pp → In → Sg → Prog HX HY Bool) {δ : Rat}

noncomputable abbrev Sel.src (Pt : Type) (n : Nat) := preSrc (S.two Pt) mkS n
include hY in
/-- Whatever realizes the ideal execution with error δ is forged with at most δ plus the success in the game. -/
theorem sel_bound {R : Res (SH Pt In HX) (SB (SPb Pt Pk Pp) HY) A C} {σ}
    (h : Realizes δ R σ (ideal (S.prg Pt) P (fun _ => S.v0) uY (S.src Pt n))) (T) :
    forge P true vf R T ≤ preEuf (S.two Pt) vf uY (toPre ((σ.comp (simPre (S.prg Pt) P mkS n selSim)).absorb T)) + δ :=
  pre_bound _ P uY ((h.trans (sel_realizes S P n hY)).mono (le_of_eq' (Rat.add_zero δ))) vf T

end Frm.Pre
