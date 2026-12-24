import Frm.RunMutHide
import Frm.CmaDef
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Arith
variable {Pt K A C : Type} [Lean.Grind.CommRing K] [FinT K]

def approve : List (Appr Pt K) → Prog (SH Pt K Empty ⊕ A) (SB K Empty ⊕ C) Unit
  | [] => .ret ()
  | a :: l => (approve l).bind fun _ => .ask (.inl (.approve a)) fun _ => .ret ()

section
variable (once : Bool) (W : List Pt) (f : K → List K → Option (K → K → K)) (P : Pol Pt) (σ : Simu A C (Qa Pt K) (Ca Pt K))
noncomputable def top : Step (σ.τ × St Pt K) (SH Pt K Empty ⊕ A) (SB K Empty ⊕ C) :=
  (σ.on (ideal (prog once W f) P 0 [] (probe Pt K))).sys.step
theorem top_hon (t e z q G) : (top once W f P σ (t, (e, z)) (.inl q)).E G =
    (((exec (prog once W f) P 0).hon e q).run (lo Pt K) z).E fun r => G (.inl r.1.1, (t, (r.1.2, r.2))) :=
  (E_map _ _ G).trans ((E_map (fun r => (r.1, (t, r.2))) ((ideal (prog once W f) P 0 [] (probe Pt K)).hon (e, z) q)
    fun x => G (.inl x.1, x.2)).trans
    (E_wrap (exec (prog once W f) P 0).hon (lo Pt K) e z q _))
theorem top_appr (l : List (Appr Pt K)) (t z G) : ((approve l).run (top once W f P σ) (t, ({}, z))).E G = G ((), (t, ({ appr := l }, z))) := by
  induction l generalizing G with
  | nil => exact E_ret _ _ _ _
  | cons a l ih =>
    rw [approve, E_run_bind, ih, E_ask, top_hon]; exact (E_ret _ _ _ _).trans (E_ret _ _ _ _)
theorem top_adv (U : Prog A C K) (t s G) : ((inR U).run (top once W f P σ) (t, s)).E G =
    ((U.via σ.step t).run (adv once W f P) s).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (run_inR (σ.on (ideal (prog once W f) P 0 [] (probe Pt K))) U (t, s) G).trans (E_run_via σ.step (adv once W f P) U t s G).symm

end

end Frm.Mut
