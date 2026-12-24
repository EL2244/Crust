import Frm.KeyPoolEx
import Frm.KeyRelSeed
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt In HX HY X J Tw Nm K G Gt : Type} [CommRing K]

/-- **The adversary of key_needed_bls loses against the pool itself**: with approvals that name the key, no session begins. -/
theorem key_named_bls [Mod K G] {P : Pol Pt} (u : List J) (j0 : J) {j j' : J} (hj : j' ≠ j) (m : In) (i : Pt) (W : List Pt)
    (mk : List Pt → G) (uY : List G) (gen : Dist K) (g : G) (enc : G → In → HX) (e : G → G → Gt) (Q : List Pt → Prop) (a : Nm) :
    forge P false (fun p m o => Ev.blsVf g enc e (p m.1) m.2 o) (scheme (pool ((Ev.bls gen g enc).prg false 0) j0) P uY
      ((box (linBox K P.cor Q)).on (poolSrc (Ev.bls (G₁ := G) gen g enc).alg 0 u (.pure 0) mk 0))) (beginOther a j j' m i W) = 0 := by
  unfold forge Pr
  rw [E_out]
  simp only [scheme, poolSrc, stdSrc, oracle, E_map, E_bind, E_pure]
  refine (E_congr _ fun k => ?_).trans (by rw [E_const, Rat.mul_zero])
  cases c : P.cor i <;>
  simp [game, beginOther, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, c, Prg.name, pool, Ev.Lev.prg, infos,
    box, call, read1, inL, inR, Cache.keep, Approved, hj, many, Ev.blsVf, viaHash, ind] <;> split <;> simp [Prog.run]

/-- **A pool with public parts on any MPC layer**: forgery is at most the game with many keys and common presignatures, plus δ + n * ε. -/
theorem pool_pre_euf {Pb Pp O Out Sg A C : Type} {δ ε : Rat} {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY}
    {D : Dist (Pp × X)} {mk d uY sim} (hD : ∀ k, F.pre k = D) (hs : Pre.Shape Γ d) (h : Pre.FinSim Γ F mk d uY sim ε) (x0 : X)
    {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) (P : Pol Pt) (B : BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat)
    (hY : uY ≠ []) (hε : 0 ≤ ε) {R : Res (BH Pt (Lab Nat (J × In)) (J → X) O) (BB (J → Pb) O) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (Pre.preSrc (manyPre F D x0 u) (fun W p _ => mk W p) n))) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true (fun p m o => vf (p m.1) m.2 o) (scheme (pool Γ j0) P uY R) T ≤
      Pre.preEuf (manyPre F D x0 u) (fun p m o => vf (p m.1) m.2 o) uY (Pre.toPre (((((σ.left HX HY).right _ _).comp
        (simRun (pool Γ j0) P B _ _)).comp (Pre.simPre (pool Γ j0) P (fun W p _ => mk W p) n
          fun a p m => sim a (p.map (· m.1)) m.2)).absorb T)) + (δ + n * ε) :=
  Pre.engine_pre P B hc hB n hY hε (pool_preShape hs j0) (pool_finSim hD h x0 hu j0) hR _ T

section sigma
open Frm.Sig
variable {Y : Type} [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- **The pool over Schnorr signatures with two public nonces realizes the presignature game with zero error.** -/
theorem pool_pair (enc₂ : Y → Y → Y → In → HX) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) (P : Pol Pt) (n : Nat) {uY : List HY}
    (hY : uY ≠ []) :
    let F := manyPre (S.two (Pt := Pt) enc₂) ((S.two (Pt := Pt) enc₂).pre (0, 0)) (0, 0) u
    Realizes 0 (ideal (pool (pair S enc₂) j0) P (fun _ => (0, 0)) uY (Pre.preSrc F (fun W p _ => .inr (W, p)) n))
      (Pre.simPre (pool (pair S enc₂) j0) P (fun W p _ => .inr (W, p)) n fun a p m => simOne id a (p.map (· m.1)) m.2)
      (Pre.preRes F P uY) :=
  (pool_pre (fun _ => rfl) (pair_shape S enc₂) (pair_sim S enc₂ uY) _ hu j0 P n hY Rat.le_refl).mono (le_of_eq' (Rat.mul_zero _))
/-- **With R opened late, the values opened for the input (w, m) form a signature under the derived key.** -/
theorem derive_valid (τ : Tw → X) {uY : List HY} (hY : uY ≠ []) (a : Nat) (W : List Pt) (m : Tw × In) (x k : X) :
    (((trace (derive K (late S) τ fun w => shiftKey S (τ w)) a [.key (S.φ x), mkSlot W] m (two x k) 2 []).prog.bind fun vs =>
      S.vfD τ (Pt := Pt) (.key (S.φ x)) m (sigOf (K := K) vs)).run (lazy uY) []).Pr (·.1) = 1 := by
  rw [trace_derive, two_shift]
  have := late_valid (Pt := Pt) S hY a W m.2 (x + τ m.1) k
  rwa [phi_add] at this
end sigma
end Frm.Key
