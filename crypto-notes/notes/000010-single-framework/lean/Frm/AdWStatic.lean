import Frm.AdWMain
namespace Frm.Ad.W
open Skel.Dist Comp
open Frm.Run
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat}
/-- **Under static corruption, over verified sums the parties need no echo.** -/
theorem noEcho_static (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (scheme Γ P uY ((vbox B).on S)) (simRun Γ P B A C) (ideal Γ P B.x0 uY S) :=
  Le.of_sim (R := Lres Γ P B uY S) (R' := Mres Γ P B uY S) (Rel Γ P B S) (fun f f' h _ => by
      have l : (Lres Γ P B uY S).init.E f = S.init.E fun σ => f (fun _ => {}, ((⟨fun _ => none, [], []⟩, σ), [])) :=
        (on_init (run Γ P) _ _).trans ((ora_init _ uY _).trans (on_init (vbox B) S _))
      have r : (Mres Γ P B uY S).init.E f' = S.init.E fun σ => f' ((fun _ _ => .idle, {}), ({}, (σ, []))) :=
        (E_map _ _ _).trans ((on_init (exec Γ P B.x0) _ _).trans (ora_init S uY _))
      refine le2 l r ?_
      exact E_mono _ fun σ => h _ _ ⟨⟨[], rfl, rfl⟩, fun _ => rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl,
        fun _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩, fun _ _ _ _ h => nomatch h⟩)
    (fun s s' q h f f' k _ => rel_hon s s' q h f f' k) fun s s' q h f f' k n => rel_adv hc hB s s' q h f f' k n
/-- The same on any MPC layer for verified sums. -/
theorem noEcho_engine (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((vbox B).on S)) :
    Realizes δ (scheme Γ P uY R) (((σ.left HX HY).right _ _).comp (simRun Γ P B A C)) (ideal Γ P B.x0 uY S) := by
  have := ((h.parL (oracle uY)).serial (run Γ P) (noEcho_static Γ P B hc hB uY S))
  rwa [Rat.add_zero] at this
end Frm.Ad.W
