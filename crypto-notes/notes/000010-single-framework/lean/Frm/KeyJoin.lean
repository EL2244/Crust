import Frm.KeyMany
import Frm.RunMain
import Frm.CmaAbs
namespace Frm.Key
section
open Lean.Grind
variable {K X : Type} [CommRing K] [Mod K X]

def Code.id : Code K X X := ⟨fun x => x, fun x => x, fun _ _ _ => rfl, fun _ => rfl⟩
def Code.inl {G : Type} [Mod K G] : Code K X (X × G) :=
  ⟨fun x => (x, 0), (·.1), fun _ _ r => Prod.ext rfl (by show (0 : G) = 0 + Mod.smul r 0; rw [Lss.smul_zero, add_zero K]), fun _ => rfl⟩
end

open Skel Comp Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY A C A' C' J K : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}

theorem lin_reads (cor : Pt → Bool) (Q : List Pt → Prop) : (linBox (X := X) (O := O) K cor Q).Reads := fun _ _ h => h.reads
theorem aff_reads (cor : Pt → Bool) (Q : List Pt → Prop) : (affBox (X := X) (O := O) K cor Q).Reads := fun _ φ h a b r => by
  rw [← sub_add (K := K) (φ a) (φ fun _ => 0), ← sub_add (K := K) (φ b) (φ fun _ => 0)]
  exact congrArg (· + φ fun _ => 0) (h.reads a b r)

/-- **Derived keys.** On any MPC layer for linear maps, a program with affine maps (such as tweak Γ t d) realizes its ideal execution. -/
theorem derived_ideal (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Q : List Pt → Prop) (uY : List HY) {S : Src Pt Pb X A C}
    {R : Res (BH Pt (Req Pt (Lab Sl In) X O) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box (linBox K P.cor Q)).on S)) :
    Realizes δ (scheme Γ P uY ((affine K).on R))
      (((((σ.right Empty Empty).comp (simAff K A C)).left HX HY).right _ _).comp (simRun Γ P (affBox K P.cor Q) A C))
      (ideal Γ P 0 uY S) :=
  engine_ideal Γ P (affBox K P.cor Q) rfl (aff_reads _ _) uY (affine_of K h)

theorem ar_pool {a b c d e : Rat} (h : a ≤ b + (d + e)) (h' : b ≤ c) : a ≤ c + d + e := by grind
/-- **One pool for many keys, on any MPC layer**: a forgery costs the sum over the keys of single-key forgeries, the error of the
MPC layer, and ε for each slot. -/
theorem pool_secure {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim} {ε : Rat}
    (hs : Shape Γ idx d) (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hn : u.Nodup) (hu : ∀ j, j ∈ u)
    (j0 : J) (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (B : BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads)
    (h0 : B.x0 = fun _ => x0) {R : Res (BH Pt (Lab Sl (J × In)) (J → X) O) (BB (J → Pb) O) A' C'} {σ}
    (hR : Realizes δ R σ ((box B).on
      (stdSrc (many F x0 u).gen (many F x0 u).pub (fun _ => D.map fun x _ => x) (fun W _ => mk W) n)))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once (fun p m o => vf (p m.1) m.2 o) (scheme (pool Γ j0) P uY R) T ≤
      lsum u (fun j => cma F vf uY (single F x0 u j (Ev.toCma (Simu.absorb
        ((((σ.left HX HY).right _ _).comp (simRun (pool Γ j0) P B _ _)).comp
          (simStd (pool Γ j0) P (fun W _ => mk W) idx n fun a p m => sim a (p.map (· m.1)) m.2)) T)))) + δ + n * ε :=
  ar_pool (Ev.realizes_cma P Γ.once _ _ uY
    (master (pool Γ j0) P B hc hB uY hR (h0 ▸ pool_realizes hs h x0 hu j0 P n hY hε)) T) (cma_many F vf uY x0 hn hu _)

end Frm.Key
