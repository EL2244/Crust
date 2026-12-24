import Frm.Joins
namespace Comp
open Skel Skel.Prog Skel.Dist Frm.Ev
variable {H B A C H' B' N M A' C' A'' C'' H₂ B₂ A₂ C₂ : Type} {δ δ' : Rat}

/-- R realizes I with the simulator S and the error δ against the one distinguisher D. -/
def RealizesAt (D : Prog (H ⊕ A') (B ⊕ C') Bool) (δ : Rat) (R : Res H B A' C') (S : Simu A' C' A C) (I : Res H B A C) : Prop :=
  pr R D ≤ pr (S.on I) D + δ

theorem pr_le {R R' : Res H B A C} (h : Le δ R R') (D) : pr R D ≤ pr R' D + δ := h _ D _ test_id
theorem pr_le0 {R R' : Res H B A C} (h : Le 0 R R') (D) : pr R D ≤ pr R' D := Rat.add_zero (pr R' D) ▸ pr_le h D
theorem pr_proto (π : Proto H' B' N M H B) (R : Res H B A C) (D) : pr (π.on R) D = pr R (π.absorb D) := out_proto π R D _
theorem Realizes.at {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R S I) (D) :
    RealizesAt D δ R S I := pr_le h D

def flip (p : Rat) (h : 0 ≤ p ∧ p ≤ 1) : Dist Bool :=
  ⟨[(true, p), (false, 1 - p)], by simp; grind, by simp; grind⟩
/-- A bound against every distinguisher with one bit of output is a realization. -/
theorem realizes_iff {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} :
    Realizes δ R S I ↔ ∀ D, RealizesAt D δ R S I := by
  refine ⟨Realizes.at, fun h α T g hg => ?_⟩
  have e : ∀ Z : Res H B A' C', pr Z (T.bind fun x => .coin (flip (g x) (hg x)) .ret) = (T.out Z.sys).E g := fun Z => by
    refine (E_out _ _ _).trans (Eq.trans (E_congr _ fun s => ?_) (E_out T Z.sys g).symm)
    rw [E_run_bind]
    exact E_congr _ fun r => by rw [E_coin]; simp only [E_ret]; simp [E, flip, ind]
  have := h (T.bind fun x => .coin (flip (g x) (hg x)) .ret)
  rwa [RealizesAt, e, e] at this

theorem RealizesAt.under {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (π : Proto H' B' N M H B) {D}
    (h : RealizesAt (π.absorb D) δ R S I) : RealizesAt D δ (π.on R) (S.right N M) (π.on I) := by
  have a := pr_le0 (commute π S I) D
  rw [RealizesAt, ← pr_proto, ← pr_proto] at h
  unfold RealizesAt; grind
theorem RealizesAt.trans {R : Res H B A'' C''} {S : Simu A'' C'' A' C'} {I : Res H B A' C'} {S₂ : Simu A' C' A C}
    {J : Res H B A C} {D} (h : RealizesAt D δ R S I) (h₂ : RealizesAt (S.absorb D) δ' I S₂ J) :
    RealizesAt D (δ + δ') R (S.comp S₂) J := by
  have a := pr_le0 (comp_le S S₂ J) D
  rw [RealizesAt, ← pr_absorb, ← pr_absorb] at h₂
  unfold RealizesAt at h ⊢; grind
/-- **Serial composition for one distinguisher.** The first error is for D with the protocol inside, the second for D with the
simulator inside. -/
theorem RealizesAt.serial {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (π : Proto H' B' N M H B)
    {S₂ : Simu (N ⊕ A) (M ⊕ C) A₂ C₂} {J : Res H' B' A₂ C₂} {D} (h : RealizesAt (π.absorb D) δ R S I)
    (h₂ : RealizesAt ((S.right N M).absorb D) δ' (π.on I) S₂ J) :
    RealizesAt D (δ + δ') (π.on R) ((S.right N M).comp S₂) J := (h.under π).trans h₂
/-- **Parallel composition for one distinguisher.** The error is for D with the other resource inside. -/
theorem RealizesAt.parL {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (Q : Res H₂ B₂ A₂ C₂) {D}
    (h : RealizesAt (absorbRes Q D) δ R S I) : RealizesAt D δ (R.par Q) (S.left A₂ C₂) (I.par Q) := by
  have a := pr_le0 (par_left S I Q) D
  have b : ∀ Z : Res H B A' C', pr (Z.par Q) D = pr Z (absorbRes Q D) := fun Z => out_par Z Q D _
  rw [RealizesAt, ← b, ← b] at h
  unfold RealizesAt; grind
theorem RealizesAt.parR {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (Q : Res H₂ B₂ A₂ C₂) {D}
    (h : RealizesAt (absorbRes' Q D) δ R S I) : RealizesAt D δ (Q.par R) (S.right A₂ C₂) (Q.par I) := by
  have a := pr_le0 (par_right S I Q) D
  have b : ∀ Z : Res H B A' C', pr (Q.par Z) D = pr Z (absorbRes' Q D) := fun Z => out_par' Z Q D _
  rw [RealizesAt, ← b, ← b] at h
  unfold RealizesAt; grind
end Comp

namespace Frm
open Skel Comp Frm.Std
variable {Pt Pb Pp In Sl X O Out Sg HX HY A C A' C' A₂ C₂ : Type} {δ ε : Rat}

/-- The distinguisher of the MPC layer: D with the honest parties and the random oracle inside. -/
noncomputable def toLayer (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY)
    (D : Prog (SH Pt In HX ⊕ ((Pt × Act Sl In) ⊕ (A ⊕ HX))) (SB Pb HY ⊕ (Unit ⊕ (C ⊕ HY))) Bool) :
    Prog (BH Pt (Lab Sl In) X O ⊕ A) (BB Pb O ⊕ C) Bool := absorbRes (oracle uY) ((run Γ P).absorb D)

/-- **Realization theorem for one distinguisher.** The MPC layer has to resist only D with the parties and H inside, and the
scheme reduction only D with the simulators inside. -/
theorem master_at (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (D)
    (h : RealizesAt (toLayer Γ P uY D) δ R σ ((box B).on S)) {F : Res (SH Pt In HX) (SB Pb HY) A₂ C₂} {τ}
    (h' : RealizesAt ((((σ.left HX HY).right _ _).comp (simRun Γ P B A C)).absorb D) ε (ideal Γ P B.x0 uY S) τ F) :
    RealizesAt D (δ + ε) (scheme Γ P uY R) ((((σ.left HX HY).right _ _).comp (simRun Γ P B A C)).comp τ) F := by
  have := (h.parL (oracle uY)).serial (run Γ P) ((run_realizes Γ P B hc hB uY S).at _)
  rw [Rat.add_zero] at this
  exact this.trans h'

/-- **Forgery on an MPC layer with computational security**: δ is the error of the layer against one distinguisher, the forgery
game of T with the parties and H inside. -/
theorem Ev.engine_cma_at {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ}
    (vf : Pb → In → Out → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer Γ P uY (game P Γ.once vf T)) δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) :
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (Ev.toCma
      (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)).absorb T)) + (δ + n * ε) :=
  Ev.ar_le (master_at Γ P B hc hB uY _ hR ((sim_realizes P B.x0 n hY hε hs h).at _))
    (Rat.le_trans (le_of_eq' (Ev.forge_absorb P Γ.once vf _ _ T)) (Ev.forge_le_cma F P Γ.once uY vf _))

/-- The same for the game with presignatures. -/
theorem Pre.engine_pre_at {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY} {mk d uY sim} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d)
    (h : Pre.FinSim Γ F mk d uY sim ε) {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ}
    (vf : Pb → In → Sg → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer Γ P uY (game P true vf T)) δ R σ ((box B).on (Pre.preSrc F mk n))) :
    forge P true vf (scheme Γ P uY R) T ≤ Pre.preEuf F vf uY (Pre.toPre
      (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (Pre.simPre Γ P mk n sim)).absorb T)) + (δ + n * ε) :=
  Ev.ar_le (master_at Γ P B hc hB uY _ hR ((Pre.pre_realizes P B.x0 n hY hε hs h).at _))
    (Rat.le_trans (le_of_eq' (Ev.forge_absorb P true vf _ _ T)) (Pre.forge_le_preEuf F P uY vf _))

/-- A bound on forgery against the ideal execution passes to such a layer. -/
theorem engine_forge_at (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (once : Bool)
    (vf : Pb → In → Out → Prog HX HY Bool) (T) (h : RealizesAt (toLayer Γ P uY (game P once vf T)) δ R σ ((box B).on S)) :
    forge P once vf (scheme Γ P uY R) T ≤
      forge P once vf (ideal Γ P B.x0 uY S) ((((σ.left HX HY).right _ _).comp (simRun Γ P B A C)).absorb T) + δ := by
  have := (h.parL (oracle uY)).serial (run Γ P) ((run_realizes Γ P B hc hB uY S).at _)
  rw [Rat.add_zero] at this
  exact Ev.ar_le this (le_of_eq' (Ev.forge_absorb P once vf _ _ T))

end Frm
