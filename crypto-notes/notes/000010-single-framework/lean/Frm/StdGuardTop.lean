import Frm.StdGuardGame
import Frm.StdGuardCond
import Frm.RunMain
namespace Frm.Std
open Skel Skel.Dist Comp Frm.Ev
variable {Pt Pb In Sl X O Out HX HY A C α : Type} {δ ε : Rat}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)}
  {bad : X → In → Out → Prop} {V : X → In → Prop}

/-- T with the simulators of the MPC layer, of the realization theorem and of the scheme reduction inside. -/
noncomputable def inside (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (mk : List Pt → Pb) (idx : Sl → Option Nat)
    (n : Nat) (sim : Sl → List Pb → In → Out → Prog HX HY (List O))
    (σ : Simu A C (BN Pt (Lab Sl In) X O ⊕ SA Pt) (BD Pt (Lab Sl In) X O ⊕ (Pb ⊕ Bool)))
    (T : Prog (SH Pt In HX ⊕ ((Pt × Act Sl In) ⊕ (A ⊕ HX))) (SB Pb HY ⊕ (Unit ⊕ (C ⊕ HY))) α) :
    Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α :=
  (simStd Γ P mk idx n sim).absorb ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).absorb T)

variable (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ : Simu A C (BN Pt (Lab Sl In) X O ⊕ SA Pt) (BD Pt (Lab Sl In) X O ⊕ (Pb ⊕ Bool))}
  (hR : Realizes δ R σ ((box B).on (stdSrc F.gen F.pub D mk n)))
theorem ar_e {a b c : Rat} : a + (b + c) ≤ a + b + c := by grind
theorem ar_f {a b c δ e s s' : Rat} (h : a ≤ b + δ) (h' : b ≤ c + (e + s)) (hs : s ≤ s') : a ≤ c + (δ + e + s') := by grind
include hc hB hY hε hR

/-- On an MPC layer the errors add. -/
theorem engine_but (hs : Shape Γ idx d) (h : OutSimBut Γ F bad D mk idx d uY sim ε) (T : Prog _ _ α) :
    Close (δ + n * ε + strays F P Γ.once uY bad (inside Γ P B mk idx n sim σ T)) (T.out (scheme Γ P uY R).sys)
      ((inside Γ P B mk idx n sim σ T).out (F.res P Γ.once uY).sys) :=
  (((engine_ideal Γ P B hc hB uY hR α T).congr (Eqv.refl _) (out_absorb _ _ T)).trans
    (sim_but P B.x0 n hY hε hs h _)).mono ar_e

/-- **Guards with a soundness error.** The program is simulatable on the inputs V k, and the test t guards program and algorithm.
The guarded scheme is the oracle of the guarded algorithm up to δ + n ε and the probability that an input outside V k passes the
guard in the single-party game. -/
theorem engine_guard (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hs : Shape Γ idx (d + 1))
    (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (T : Prog _ _ α) :
    let T' := inside (guardPrg t Γ) P B mk idx n (guardSim sim) σ T
    Close (δ + n * ε + unsound (guardAlg t F) uY (Passes V) (toAsk T')) (T.out (scheme (guardPrg t Γ) P uY R).sys)
      (T'.out ((guardAlg t F).res P Γ.once uY).sys) :=
  (engine_but (F := guardAlg t F) P B hc hB n hY hε hR (guard_shape t hs) (h.guard t hF hε) T).mono
    (Rat.add_le_add_left.2 (strays_le_unsound _ P _ uY _ _))

variable (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total F uY) (hs : Shape Γ idx d)
include hP hF hs
/-- **Restricted approvals.** The program is simulatable on the inputs V k. The scheme is the oracle up to δ + n ε and the
probability that an honest party approves an input outside V k. -/
theorem engine_approved (h : OutSimOn Γ F V D mk idx d uY sim ε) (T : Prog _ _ α) :
    Close (δ + n * ε + offside F P Γ.once uY V (inside Γ P B mk idx n sim σ T)) (T.out (scheme Γ P uY R).sys)
      ((inside Γ P B mk idx n sim σ T).out (F.res P Γ.once uY).sys) :=
  (engine_but P B hc hB n hY hε hR hs (h.but hF hε) T).mono (Rat.add_le_add_left.2 (strays_le_offside _ P _ uY hP V _))

end Frm.Std
