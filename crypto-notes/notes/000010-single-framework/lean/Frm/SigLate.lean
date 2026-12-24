import Frm.SigDef
import Frm.StdMain
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

def mkSlot (W : List Pt) : Pub Pt Y := .slot W none
/-- Reveal R, then z. -/
def simLate (_ : Nat) (_ : List (Pub Pt Y)) (_ : In) (o : Y × X) : Prog HX HY (List (Y × X)) := .ret [(o.1, 0), (0, o.2)]

theorem late_shape : Std.Shape (late (Pt := Pt) S) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _, _ => simp only [late]
  reads a p m vs := by
    simp only [late]
    split
    · intro φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp)]
    · intro y φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h; cases h

theorem late_sim (uY : List HY) :
    Std.OutSim (late (Pt := Pt) S) S.alg (fun _ => Dist.unif S.uX) mkSlot some 2 uY (simLate (K := K)) 0 where
  key _ _ _ _ _ h := by cases h
  slot k a g W m τ _ _ := fun G _ => by
    simp only [Std.trace, late, Std.hbind, Sigma.alg, mkSlot, HP.prog, Std.two, simLate, Prog.bind, E_bind,
      List.nil_append, List.cons_append, Rat.add_zero]
    exact le_of_eq' (E_coin (lazy uY) _ _ τ G).symm

/-- **Late commitment.** On n nonces, opening φ k and then k + c x realizes the single-party signer with no error. -/
theorem late_realizes (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal (late S) P 0 uY (Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) mkSlot n))
      (Std.simStd (late S) P mkSlot some n (simLate (K := K))) (S.alg.res P true uY) :=
  (Std.sim_realizes P 0 n hY Rat.le_refl (late_shape S) (late_sim S uY)).mono (le_of_eq' (Rat.mul_zero _))

end Frm.Sig
