import Frm.PubPreInst
import Frm.InvPreBbs
namespace Frm.Pub
open Skel Skel.Dist Comp Lean.Grind Frm.Std Frm.Pre Frm.Key
variable {Pt Pb Pb' Pp X X' O O' In Out Sg HX HY A C : Type} {δ ε : Rat}

/-- **Input-free openings, with the distance averaged over the state**: a forgery is one in the game with presignatures. -/
theorem published_avg {Z : Par X' O'} {V : View (Pb' × Option O') X' O' Pb X O} {gen : Dist X'} {pub : X' → Pb'} {D : X' → Dist X'}
    {mk₀ : List Pt → Pb'} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp} {back : Pp → O'}
    {key : Pb → Pb'} {B' : BoxPar Pt X' O'} {B : BoxPar Pt X O} {n : Nat} {Γ : Prg Pt Pb In Nat X O HX HY} {d uY sm}
    {A₀ : X → Dist Pp} {C₀ : X → Pp → Dist X} (H : Shows Z V.f V.pr gen pub D mk₀ F mk π back key)
    (hV : V.Fits B' B) (hB' : B'.Reads) (P : Pol Pt) (hc : B.cor = P.cor) (hB : B.Reads) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Pre.Shape Γ d) (hp : Split F A₀ C₀) (h : FinAvg Γ F A₀ C₀ mk d uY sm ε)
    {R : Res (BH Pt (Req Pt (Lab Nat In) X O ⊕ Nat) X' O') (BB Pb' O') A C} {σ}
    (hR : Realizes δ R σ ((box B').on (stdSrc gen pub D mk₀ n))) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY (published Z V B' B R)) T ≤
      preEuf F vf uY (toPre ((((((simPublished Z V B' back key σ).left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
        (simRun Γ P B _ _)).comp (simPre Γ P mk n sm)).absorb T)) + (δ + n * ε) :=
  engine_avg P B hc hB n hY hε hs hp h (published_layer H hV hB' hR) vf T

open Frm.Inv
variable {K G G₂ Gt : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (u : List K) (g₂ : G₂) (pt : In → HX) (Bm : In → HY → G)
  (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY}
def bbsZ (G : Type) [Mod K G] : Par (V K) (W K G) := slotPar false fun _ k => (k.2.2.1, 0, 0)
def bbsV (K G : Type) [Field K] : View (Inv.Pub Pt G₂ Unit × Option (W K G)) (V K) (W K G) (Inv.Pub Pt G₂ K) (V K) (W K G) where
  f p := match p.1 with | .key y => .key y | .slot S _ => .slot S ((p.2.map (·.1)).getD 0)
  pr := id
  enc := id
  dec := id
  dec_enc _ := rfl
def hideExp : Inv.Pub Pt G₂ K → Inv.Pub Pt G₂ Unit | .key y => .key y | .slot S _ => .slot S ()
/-- A key x, and slots (ω, ω x, θ) with nothing public. -/
noncomputable def bbsSrc : Src Pt (Inv.Pub Pt G₂ Unit) (V K) (Std.SA Pt) (Inv.Pub Pt G₂ Unit ⊕ Bool) :=
  stdSrc ((unif u).map fun x => (x, 0, 0, 0)) (fun k => .key (Mod.smul k.1 g₂))
    (fun k => (unif u).bind fun e => (unif u).map fun ρ => (ρ, ρ * k.1, e, 0)) (.slot · ()) n
theorem bbs_shows : Shows (bbsZ G) (bbsV K G).f (bbsV (Pt := Pt) (G₂ := G₂) K G).pr ((unif u).map fun x => (x, 0, 0, 0))
    (fun k => .key (Mod.smul k.1 g₂)) (fun k => (unif u).bind fun e => (unif u).map fun ρ => (ρ, ρ * k.1, e, 0)) (.slot · ())
    (bbsPre (Pt := Pt) u g₂ pt Bm) .slot (fun _ _ k => k.2.2.1) (fun e => (e, 0, 0)) hideExp :=
  ⟨rfl, fun _ => slotPar_mem _ _ _, fun _ => ⟨_, rfl, fun _ _ _ => rfl⟩, fun _ => (E_map _ _ _).symm,
    fun _ _ _ _ => by simp only [bbsPre, E_map, E_bind]; rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
/-- **BBS with θ opened in preprocessing**, on any MPC layer for a key and hidden slots. -/
theorem published_bbs (E : Pairing K G G₂ Gt) (hu : Inv.All u) (hg : g₂ ≠ 0) (hY : uY ≠ []) {R : Res _ _ A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (bbsSrc u g₂ n))) (T) :
    forge P true (bbsPVf g₂ pt Bm E)
        (scheme (bbsP pt Bm) P uY (published (bbsZ G) (bbsV K G) (linBox K P.cor Q) (linBox K P.cor Q) R)) T ≤
      preEuf (bbsPre u g₂ pt Bm) (bbsPVf g₂ pt Bm E) uY (toPre ((((((simPublished (bbsZ G) (bbsV K G) (linBox K P.cor Q)
        (fun e => (e, 0, 0)) hideExp σ).left HX HY).right _ Unit).comp (simRun (bbsP pt Bm) P (linBox K P.cor Q) _ _)).comp
          (simPre (bbsP pt Bm) P .slot n (bbsSim u g₂ pt Bm))).absorb T)) + δ := by
  have := published_avg (bbs_shows u g₂ pt Bm) ((bbsV K G).fits_lin rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) P.cor Q) (lin_reads _ _) P
    rfl (lin_reads _ _) hY Rat.le_refl (bbsP_shape pt Bm) (bbsP_split u g₂ pt Bm hu) (bbsP_avg u g₂ pt Bm hu hg uY) hR
    (bbsPVf g₂ pt Bm E) T
  rwa [Rat.mul_zero, Rat.add_zero] at this
end Frm.Pub
