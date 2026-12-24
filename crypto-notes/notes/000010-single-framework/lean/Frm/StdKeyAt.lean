import Frm.PreDef
import Frm.Joins
namespace Frm
open Skel Skel.Dist Comp
variable {K Pt Pb Pp In Sl X O Out HX HY H B A C D A' C' : Type} {δ ε : Rat}

section mix
variable {d : Dist K} {R : Res H B A C} {Rk : K → Res H B A C}
theorem Mix.simu (h : Mix d R Rk) (S : Simu A' C' A C) : Mix d (S.on R) fun k => S.on (Rk k) := fun α T g =>
  (out_absorb S R T g).trans ((h α _ g).trans (E_congr _ fun k => (out_absorb S (Rk k) T g).symm))
/-- **A realization key by key, with one simulator, gives the realization for a random key.** -/
theorem Mix.realizes {I : Res H B A' C'} {Ik : K → Res H B A' C'} (hR : Mix d R Rk) (hI : Mix d I Ik) {S : Simu A C A' C'}
    (hδ : 0 ≤ δ) (h : ∀ k, d.Supp k → Realizes δ (Rk k) S (Ik k)) : Realizes δ R S I := fun α T g hg => by
  rw [hR, hI.simu S]
  refine Rat.le_trans (E_mono_supp fun k hk => h k hk α T g hg) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ hδ fun _ _ => Rat.le_refl)
end mix

namespace Std
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat}
  {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {k : X}
theorem OutSim.at (h : OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k) : OutSim Γ (F.at k) D mk idx d uY sim ε where
  key k' a m τ e := h.key k' a m τ (supp_pure e ▸ hk)
  slot k' a g W m τ e := h.slot k' a g W m τ (supp_pure e ▸ hk)
/-- **Simulation from the output, key by key.** One simulator, which does not depend on the key, serves every key, so the
distinguisher may know the key. -/
theorem sim_realizes_key (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k) :
    Realizes (n * ε) (ideal Γ P x0 uY (stdSrc (.pure k) F.pub D mk n)) (simStd Γ P mk idx n sim) ((F.at k).res P Γ.once uY) :=
  sim_realizes (F := F.at k) P x0 n hY hε hs (h.at hk)
/-- The same on an MPC layer for the source with the key k. -/
theorem _root_.Frm.Ev.engine_alg_key (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ [])
    (hε : 0 ≤ ε) (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k)
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ} (hR : Realizes δ R σ ((box B).on (stdSrc (.pure k) F.pub D mk n))) :
    Realizes (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)) ((F.at k).res P Γ.once uY) :=
  master Γ P B hc hB uY hR (sim_realizes_key P B.x0 n hY hε hs h hk)
end Std

namespace Pre
variable {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {k : X}
theorem FinSim.at (h : FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) : FinSim Γ (F.at k) mk d uY sim ε :=
  fun k' z g W m τ e => h k' z g W m τ (supp_pure e ▸ hk)
/-- **The scheme with presignatures, key by key.** -/
theorem pre_realizes_key (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ d)
    (h : FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) :
    Realizes (n * ε) (ideal Γ P x0 uY (preSrc (F.at k) mk n)) (simPre Γ P mk n sim) (preRes (F.at k) P uY) :=
  pre_realizes P x0 n hY hε hs (h.at hk)
theorem engine_pre_key (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Shape Γ d) (h : FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (preSrc (F.at k) mk n))) :
    Realizes (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)) (preRes (F.at k) P uY) :=
  master Γ P B hc hB uY hR (pre_realizes_key P B.x0 n hY hε hs h hk)
end Pre

end Frm
