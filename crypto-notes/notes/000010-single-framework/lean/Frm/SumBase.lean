import Frm.RunInv
import Frm.SumSim
namespace Frm.Sum
open Skel Skel.Dist Comp Classical
variable {Pt Pb X O HX HY A C α : Type}

theorem det_yields {τ : Table HX HY} {h : HP HX HY α} {o} (d : det τ h = some o) : Yields h o := by
  induction h with
  | ret a => cases d; exact .ret _
  | ask x k ih =>
    simp only [det] at d
    cases l : look τ x with
    | none => rw [l] at d; cases d
    | some y => rw [l] at d; exact .ask y (ih y d)
theorem rd_ext {c c' : Cache Pb X} (e : CExt c c') (x0 : X) {G p} (h : pubs c G = some p) {φ : (Nat → X) → O} (r : Rd G φ) :
    φ (c'.val x0) = φ (c.val x0) := (r _ _ (Run.val_ext e x0 h)).symm

section low
variable (S : Src Pt Pb X A C) (uY : List HY)
noncomputable def low : Step (S.σ × Table HX HY) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) := (S.par (oracle uY)).hon
noncomputable def lowA : Step (S.σ × Table HX HY) (A ⊕ HX) (C ⊕ HY) := (S.par (oracle uY)).adv
theorem E_lowL (P : SP Pt Pb X α) (s : S.σ) (τ : Table HX HY) (G) :
    ((inL P).run (low S uY) (s, τ)).E G = (P.run S.hon s).E fun r => G (r.1, (r.2, τ)) :=
  E_inL (st := low S uY) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) P s G
theorem E_lowR (P : Prog HX HY α) (s : S.σ) (τ : Table HX HY) (G) :
    ((inR P).run (low S uY) (s, τ)).E G = (P.run (lazy uY) τ).E fun r => G (r.1, (s, r.2)) :=
  E_inR (st := low S uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) P τ G
theorem E_read1 (st : Step S.σ (Pt × Nat) (Option (Pb × X))) (c : Cache Pb X) (i : Pt) (g : Nat) (s : S.σ) (G) :
    ((read1 c i g).run st s).E G = (st s (i, g)).E fun r => match r.1 with
      | some x => G (((c.keep g x g).map (·.1), c.keep g x), r.2)
      | none => G ((none, c), r.2) := by
  unfold read1; rw [E_ask]; refine E_congr _ fun r => ?_
  obtain ⟨_ | x, s'⟩ := r <;> exact E_ret _ _ _ _
end low

end Frm.Sum
