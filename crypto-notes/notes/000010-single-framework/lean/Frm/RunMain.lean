import Frm.RunRel
namespace Frm
open Comp
variable {Pt Pb In Sl X O HX HY A C A' C' A₂ C₂ : Type} {δ ε : Rat}

/-- **Parties over verified openings realize the ideal execution**, for every program, policy and source. -/
theorem run_realizes (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (scheme Γ P uY ((box B).on S)) (simRun Γ P B A C) (ideal Γ P B.x0 uY S) :=
  Le.of_sim (R := Run.Lres Γ P B uY S) (R' := Run.Mres Γ P B uY S) (Run.Rel Γ P B S) (fun f f' h _ => Run.rel_init f f' h)
    (fun s s' q h f f' k _ => Run.rel_hon s s' q h f f' k) fun s s' q h f f' k n => Run.rel_adv hc hB s s' q h f f' k n

/-- An MPC layer with error δ gives the ideal execution with error δ. -/
theorem engine_ideal (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((box B).on S)) :
    Realizes δ (scheme Γ P uY R) (((σ.left HX HY).right _ _).comp (simRun Γ P B A C)) (ideal Γ P B.x0 uY S) := by
  have := ((h.parL (oracle uY)).serial (run Γ P) (run_realizes Γ P B hc hB uY S))
  rwa [Rat.add_zero] at this

/-- **Realization theorem.** The error of the MPC layer and the error of the scheme reduction add. -/
theorem master (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((box B).on S)) {F : Res (SH Pt In HX) (SB Pb HY) A₂ C₂} {τ}
    (h' : Realizes ε (ideal Γ P B.x0 uY S) τ F) :
    Realizes (δ + ε) (scheme Γ P uY R) ((((σ.left HX HY).right _ _).comp (simRun Γ P B A C)).comp τ) F :=
  (engine_ideal Γ P B hc hB uY h).trans h'

end Frm
