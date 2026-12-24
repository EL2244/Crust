import Frm.RunForDoor
import Frm.StdGuardKey
import Frm.StdKeyMix
import Frm.CmaTag
import Frm.MacCap
namespace Frm
open Skel Skel.Prog Comp Frm.Ev
variable {Pt Pb Pp In Rq Sl X O Out Sg HX HY A C A' C' Z : Type} {δ ε : Rat} {uY : List HY}

/-- **Any game on the protocol, for one distinguisher.** Replacing the layer R by the resource I with the simulator σ costs the
error of R against D with the parties and H inside, and I with σ is a layer with error 0. -/
theorem layer_at (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'}
    {σ : Simu A' C' A C} {I} {D} (h : RealizesAt (toLayer Γ P uY D) δ R σ I) :
    pr (scheme Γ P uY R) D ≤ pr (scheme Γ P uY (σ.on I)) D + δ ∧ Realizes 0 (σ.on I) σ I := by
  have e : ∀ Y : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C', pr (scheme Γ P uY Y) D = pr Y (toLayer Γ P uY D) :=
    fun Y => (pr_proto _ _ D).trans (out_par Y _ _ _)
  exact ⟨by rw [e, e]; exact h, le_self _⟩
theorem ar_at {a b c s : Rat} (h : a ≤ b + δ) (h' : b ≤ c + (0 + ε + s)) : a ≤ c + (δ + ε + s) := by grind
theorem ar_at' {a b c : Rat} (h : a ≤ b + δ) (h' : b ≤ c + (0 + ε)) : a ≤ c + (δ + ε) := by grind

namespace Std
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat}
  {d : Nat} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {V : X → In → Prop} {k : X}
  (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ : Simu A C (BN Pt (Lab Sl In) X O ⊕ SA Pt) (BD Pt (Lab Sl In) X O ⊕ (Pb ⊕ Bool))}
include hc hB hY hε
/-- Guards, key by key, with the error of the layer against T with the parties and H inside. -/
theorem engine_guard_key_at (hk : F.gen.Supp k) (t : Pb → In → HP HX HY Bool) (hF : Total (F.at k) uY)
    (hs : Shape Γ idx (d + 1)) (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (T)
    (hR : RealizesAt (toLayer (guardPrg t Γ) P uY T) δ R σ ((box B).on (stdSrc (.pure k) F.pub D mk n))) :
    let T' := inside (guardPrg t Γ) P B mk idx n (guardSim sim) σ T
    pr (scheme (guardPrg t Γ) P uY R) T ≤ pr (((guardAlg t F).at k).res P Γ.once uY) T' +
      (δ + n * ε + unsound ((guardAlg t F).at k) uY (Passes V) (toAsk T')) :=
  have a := layer_at _ P uY hR
  ar_at a.1 (engine_guard_key P B hc hB n hY hε hk a.2 t hF hs h T _ test_id)
/-- Restricted approvals, key by key, likewise. -/
theorem engine_approved_key_at (hk : F.gen.Supp k) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total (F.at k) uY)
    (hs : Shape Γ idx d) (h : OutSimOn Γ F V D mk idx d uY sim ε) (T)
    (hR : RealizesAt (toLayer Γ P uY T) δ R σ ((box B).on (stdSrc (.pure k) F.pub D mk n))) :
    let T' := inside Γ P B mk idx n sim σ T
    pr (scheme Γ P uY R) T ≤ pr ((F.at k).res P Γ.once uY) T' + (δ + n * ε + offside (F.at k) P Γ.once uY V T') :=
  have a := layer_at _ P uY hR
  ar_at a.1 (engine_approved_key P B hc hB n hY hε hk a.2 hP hF hs h T _ test_id)
/-- Forgery with a guard, with the error of the layer against the forgery game of T with the parties and H inside. -/
theorem forge_guard_at (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hs : Shape Γ idx (d + 1))
    (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (vf : Pb → In → Option Out → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer (guardPrg t Γ) P uY (game P Γ.once vf T)) δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) :
    let T' := inside (guardPrg t Γ) P B mk idx n (guardSim sim) σ T
    forge P Γ.once vf (scheme (guardPrg t Γ) P uY R) T ≤
      cma (guardAlg t F) vf uY (toCma T') + (δ + n * ε + unsound (guardAlg t F) uY (Passes V) (toAsk T')) :=
  have a := layer_at _ P uY hR
  ar_at a.1 (forge_guard P B hc hB n hY hε a.2 t hF hs h vf T)
/-- Forgery with restricted approvals, likewise. -/
theorem forge_approved_at (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total F uY) (hs : Shape Γ idx d)
    (h : OutSimOn Γ F V D mk idx d uY sim ε) (vf : Pb → In → Out → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer Γ P uY (game P Γ.once vf T)) δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) :
    let T' := inside Γ P B mk idx n sim σ T
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (toCma T') + (δ + n * ε + offside F P Γ.once uY V T') :=
  have a := layer_at _ P uY hR
  ar_at a.1 (forge_approved P B hc hB n hY hε a.2 hP hF hs h vf T)
end Std

namespace Pre
open Frm.Std (guardPrg guardSim Passes)
variable {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {V : X → In → Prop} {k : X}
  (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ : Simu A C (BN Pt (Lab Nat In) X O ⊕ Std.SA Pt) (BD Pt (Lab Nat In) X O ⊕ SC Pb Pp)}
include hc hB hY hε
/-- The scheme with presignatures, key by key, for one distinguisher. -/
theorem engine_pre_key_at (hs : Shape Γ d) (h : FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) (T)
    (hR : RealizesAt (toLayer Γ P uY T) δ R σ ((box B).on (preSrc (F.at k) mk n))) :
    RealizesAt T (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simPre Γ P mk n sim)) (preRes (F.at k) P uY) :=
  master_at Γ P B hc hB uY T hR ((pre_realizes_key P B.x0 n hY hε hs h hk).at _)
/-- Forgery with a guard and presignatures, with the error of the layer against one distinguisher. -/
theorem forge_guard_at (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hs : Shape Γ (d + 1))
    (h : FinSimOn Γ F V mk (d + 1) uY sim ε) (vf : Pb → In → Sg → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer (guardPrg t Γ) P uY (game P true vf T)) δ R σ ((box B).on (preSrc F mk n))) :
    let T' := inside (guardPrg t Γ) P B mk n (guardSim sim) σ T
    forge P true vf (scheme (guardPrg t Γ) P uY R) T ≤
      preEuf (guardTwo t F) vf uY (toPre T') + (δ + n * ε + strays (guardTwo t F) P uY (Passes V) T') :=
  have a := layer_at _ P uY hR
  ar_at a.1 (forge_guard P B hc hB n hY hε a.2 t hF hs h vf T)
/-- Forgery with restricted approvals and presignatures, likewise. -/
theorem forge_approved_at (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total F uY) (hs : Shape Γ d)
    (h : FinSimOn Γ F V mk d uY sim ε) (vf : Pb → In → Sg → Prog HX HY Bool) (T)
    (hR : RealizesAt (toLayer Γ P uY (game P true vf T)) δ R σ ((box B).on (preSrc F mk n))) :
    let T' := inside Γ P B mk n sim σ T
    forge P true vf (scheme Γ P uY R) T ≤ preEuf F vf uY (toPre T') + (δ + n * ε + offside F P uY V T') :=
  have a := layer_at _ P uY hR
  ar_at a.1 (forge_approved P B hc hB n hY hε a.2 hP hF hs h vf T)
end Pre

/-- **TS-UF-4 by requests**, with the error of the layer against this game of Z with the parties and H inside. -/
theorem Ev.level4_requests_at (π : Rq → In) (vf : Pb → In → Out → Prog HX HY Bool) {Γ : Prg Pt Pb In Sl X O HX HY}
    {F : Alg X Pb In Out HX HY} {D mk idx d sim} (Cs : List Pt) (T : Nat) (B : BoxPar Pt X O) (hc : B.cor = (thr Cs T).cor)
    (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (ho : Γ.once = true) (hs : Std.Shape Γ idx d)
    (h : Std.OutSim Γ F D mk idx d uY sim ε) {R : Res (BH Pt (Lab Sl Rq) X O) (BB Pb O) A C} {σ} (Z) :
    let tf (l : List (Appr Pt Rq)) (x : Rq) := Named l → ∃ y, π y = π x ∧ tf4 Cs T l y
    RealizesAt (toLayer (Γ.on π) (thr Cs T) uY ((Z.via note []).bind (lastTf tf fun k x => vf k (π x)))) δ R σ
      ((box B).on (Std.stdSrc F.gen F.pub D mk n)) →
    forgeTf tf (fun k x => vf k (π x)) (scheme (Γ.on π) (thr Cs T) uY R) Z ≤
      cma F vf uY (onCma π (((((σ.left HX HY).right _ _).comp (simRun (Γ.on π) (thr Cs T) B _ _)).comp
        (Std.simStd (Γ.on π) (thr Cs T) mk idx n fun a p x => sim a p (π x))).absorb Z)) + (δ + n * ε) := fun hR =>
  have a := layer_at _ _ uY hR
  ar_at' a.1 (level4_requests π vf Cs T B hc hB n hY hε ho hs h a.2 Z)

/-- **The premise is met in the forgery games.** F_open with a back door has the error q/|K| against both games of an adversary
that tries q passwords. -/
theorem door_games (K : Type) [Arith.FinT K] (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY) (B : BoxPar Pt X O)
    (S : Src Pt Pb X A C) (z : ((box (L := Lab Sl In) B).on S).σ → Z) (once : Bool) (tf : List (Appr Pt In) → In → Prop)
    (vf : Pb → In → Out → Prog HX HY Bool) {q : Nat} {T}
    (b : Budget (advCost _ (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0))) T q) :
    ∀ G ∈ [game P once vf T, (T.via note []).bind (lastTf tf vf)], RealizesAt (toLayer Γ P uY G) (q * (1 / (Arith.card K : Nat)))
      (Pw.door K ((box B).on S) z) (Pw.shut K _ _ Z) ((box B).on S) := by
  intro G hG
  refine door_at K Γ P uY B S z ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl <;>
    refine Prog.Budget.bind (m := 0) (Prog.Budget.via (fun _ _ => by exact ⟨Nat.le_refl _, fun _ => trivial⟩) b _)
      fun r => ⟨Nat.zero_le _, fun a => ?_⟩ <;>
    (dsimp only; split
     · split; trivial; exact budget_viaHash _ _ _
     · trivial)
end Frm
