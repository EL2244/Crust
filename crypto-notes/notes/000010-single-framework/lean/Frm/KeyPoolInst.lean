import Frm.KeyAt
import Frm.SigFit
namespace Frm.Key
open Skel Skel.Dist Comp Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY A' C' J K : Type} {δ ε : Rat}

/-- The source of a pool: one key for each j in u as record 0, and n slots drawn from D. -/
noncomputable abbrev poolSrc (F : Alg X Pb In Out HX HY) (x0 : X) (u : List J) (D : Dist X) (mk : List Pt → Pb) (n : Nat) :=
  stdSrc (many F x0 u).gen (many F x0 u).pub (fun _ => D.map fun x _ => x) (fun W _ => mk W) n
/-- Sim under the key that the input names. -/
abbrev poolSim (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (a : Sl) (p : List (J → Pb)) (m : J × In) :=
  sim a (p.map (· m.1)) m.2

/-- **One pool for many keys on any MPC layer realizes the oracle with all keys.** -/
theorem pool_engine {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim}
    (hs : Shape Γ idx d) (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J)
    (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (B : BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads)
    {R : Res (BH Pt (Lab Sl (J × In)) (J → X) O) (BB (J → Pb) O) A' C'} {σ}
    (hR : Realizes δ R σ ((box B).on (poolSrc F x0 u D mk n))) :
    Realizes (δ + n * ε) (scheme (pool Γ j0) P uY R) ((((σ.left HX HY).right _ _).comp (simRun (pool Γ j0) P B _ _)).comp
      (simStd (pool Γ j0) P (fun W _ => mk W) idx n (poolSim sim))) ((many F x0 u).res P Γ.once uY) :=
  Ev.engine_alg (Γ := pool Γ j0) (F := many F x0 u) P B hc hB n hY hε (pool_shape hs j0) (pool_outSim h x0 hu j0) hR

section sets
/-- Γ with another rule for the set of a slot. -/
def withSets (Γ : Prg Pt Pb In Sl X O HX HY) (w : Sl → List Pb → Option (List Pt)) : Prg Pt Pb In Sl X O HX HY := { Γ with W := w }
theorem trace_sets (Γ : Prg Pt Pb In Sl X O HX HY) (w a p m v) (d : Nat) : ∀ vs, trace (withSets Γ w) a p m v d vs = trace Γ a p m v d vs := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun vs => congrArg (hbind _) (funext fun o => by cases o with | none => rfl | some φ => exact ih _)
/-- **The rule for the set of a slot is free**: the bound for a pool holds for every rule w on the public data of all keys. -/
theorem pool_sets {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim}
    (hs : Shape Γ idx d) (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hn : u.Nodup) (hu : ∀ j, j ∈ u)
    (j0 : J) (w : Sl → List (J → Pb) → Option (List Pt)) (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (B : BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads)
    {R : Res (BH Pt (Lab Sl (J × In)) (J → X) O) (BB (J → Pb) O) A' C'} {σ}
    (hR : Realizes δ R σ ((box B).on (poolSrc F x0 u D mk n))) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once (fun p m o => vf (p m.1) m.2 o) (scheme (withSets (pool Γ j0) w) P uY R) T ≤
      lsum u (fun j => cma F vf uY (single F x0 u j (Ev.toCma (Simu.absorb
        ((((σ.left HX HY).right _ _).comp (simRun (withSets (pool Γ j0) w) P B _ _)).comp
          (simStd (withSets (pool Γ j0) w) P (fun W _ => mk W) idx n (poolSim sim))) T)))) + δ + n * ε :=
  have s := pool_shape hs j0
  have o := pool_outSim h x0 hu j0
  ar_pool (Ev.engine_cma (Γ := withSets (pool Γ j0) w) (F := many F x0 u) P B hc hB n hY hε ⟨s.groups, s.fresh, s.depth, s.reads⟩
    ⟨fun k a m τ x y => by rw [trace_sets]; exact o.key k a m τ x y,
     fun k a g W m τ x y => by simp only [trace_sets]; exact o.slot k a g W m τ x y⟩ hR _ T) (cma_many F vf uY x0 hn hu _)
end sets

variable [CommRing K]
section schnorr
open Frm.Sig
variable {Y : Type} [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
theorem late_maps : Maps (late (Pt := Pt) S) (Lin K) := fun a p m vs => by
  simp only [late]; split
  · intro φ e; cases e; exact lin_com S a
  · intro y φ e; cases e; exact lin_resp a _
  · intro φ e; cases e
/-- **Schnorr with late R, one pool of nonces for many keys, on any MPC layer for linear maps.** -/
theorem pool_schnorr {u : List J} (hn : u.Nodup) (hu : ∀ j, j ∈ u) (j0 : J) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat)
    {uY : List HY} (hY : uY ≠ []) {R : Res (BH Pt (Lab Nat (J × In)) (J → X) (Y × X)) (BB (J → Pub Pt Y) (Y × X)) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (poolSrc S.alg 0 u (unif S.uX) mkSlot n))) (T) :
    Maps (pool (late (Pt := Pt) S) j0) (Lin K) ∧
    forge P true (fun p m o => S.vf (p m.1) m.2 o) (scheme (pool (late S) j0) P uY R) T ≤
      lsum u (fun j => cma S.alg S.vf uY (single S.alg 0 u j (Ev.toCma (Simu.absorb
        ((((σ.left HX HY).right _ _).comp (simRun (pool (late S) j0) P (linBox K P.cor Q) _ _)).comp
          (simStd (pool (late S) j0) P (fun W _ => mkSlot W) some n (poolSim (simLate (K := K))))) T)))) + δ := by
  have := pool_secure (late_shape S) (late_sim S uY) 0 hn hu j0 P n hY Rat.le_refl (linBox K P.cor Q) rfl (lin_reads _ _) rfl hR S.vf T
  rw [Rat.mul_zero, Rat.add_zero] at this
  exact ⟨pool_lin (late_maps S) j0, this⟩
end schnorr

section derive
variable {Tw : Type} [Mod K X] [Mod K O]
/-- **A pool with derived keys**, on any MPC layer for linear maps: the input names key and tweak. -/
theorem pool_derive {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim}
    (hs : Shape Γ idx d) {τ : Tw → X} (h : ∀ k w, F.gen.Supp k → OutSim Γ (F.at (k + τ w)) (fun _ => D) mk idx d uY sim ε)
    {dp : Tw → Pb → Pb} (hp : ∀ k w, F.pub (k + τ w) = dp w (F.pub k))
    (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    {R : Res (BH Pt (Req Pt (Lab Sl (J × Tw × In)) (J → X) O) (J → X) O) (BB (J → Pb) O) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (poolSrc F x0 u D mk n))) :
    Realizes (δ + n * ε) (scheme (pool (derive K Γ τ dp) j0) P uY ((affine K).on R))
      ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp
        (simRun (pool (derive K Γ τ dp) j0) P (affBox K P.cor Q) _ _)).comp
        (simStd (pool (derive K Γ τ dp) j0) P (fun W _ => mk W) idx n (poolSim fun a p m => sim a (onHead (dp m.1) p) m.2)))
      ((many (related K F τ) x0 u).res P Γ.once uY) :=
  pool_engine (Γ := derive K Γ τ dp) (F := related K F τ) (derive_shape K hs τ dp) (derive_outSim K hs h hp) x0 hu j0 P n hY hε
    (affBox K P.cor Q) rfl (aff_reads _ _) (affine_of K hR)
end derive
end Frm.Key
