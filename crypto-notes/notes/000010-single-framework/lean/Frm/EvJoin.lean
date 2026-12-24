import Frm.StdCost
import Frm.RunMain
import Frm.EvInst
import Frm.EvFlood
import Frm.LssAlg
namespace Frm.Ev
open Skel Comp Frm.Std Lean.Grind
variable {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat}

/-- **A program that is simulatable from the output, on any MPC layer for the standard source, realizes the single-party algorithm.** -/
theorem engine_alg {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) :
    Realizes (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)) (F.res P Γ.once uY) :=
  master Γ P B hc hB uY hR (sim_realizes P B.x0 n hY hε hs h)
/-- **So it is unforgeable if the single-party scheme is**: one explicit adversary, the errors add. -/
theorem engine_cma {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (toCma
      (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)).absorb T)) + (δ + n * ε) :=
  realizes_cma P Γ.once vf F uY (engine_alg P B hc hB n hY hε hs h hR) T

/-- The instance of F_open that opens linear maps among the sets Q. -/
def linBox (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor : Pt → Bool) (Q : List Pt → Prop) (x0 : X) : BoxPar Pt X O :=
  ⟨cor, Q, Lin K, x0⟩

end Frm.Ev
