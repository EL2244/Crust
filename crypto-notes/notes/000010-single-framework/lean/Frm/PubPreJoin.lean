import Frm.PubPre
import Frm.PubMap
import Frm.PubTop
import Frm.Joins
namespace Frm.Pub
open Skel Comp Frm.Std Frm.Pre
variable {Pt Pb Pb' Pp L X X' O O' In Out Sg HX HY A C : Type} {δ ε : Rat}

/-- For each record besides the key, open χ of the key and the record. The key is read only if key = true. -/
def slotPar (key : Bool) (χ : X → X → O) : Par X O where
  D g := if key then [0, g] else [g]
  ψ g := match g with | 0 => none | g + 1 => some fun v => χ (v 0) (v (g + 1))
theorem slotPar_mem (key : Bool) (χ : X → X → O) (g : Nat) : g ∈ (slotPar key χ).D g := by cases key <;> simp [slotPar]

variable {Z : Par X' O'} {V : View (Pb' × Option O') X' O' Pb X O} {gen : Dist X'} {pub : X' → Pb'} {D : X' → Dist X'}
  {mk₀ : List Pt → Pb'} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp} {back : Pp → O'}
  {key : Pb → Pb'} {B' : BoxPar Pt X' O'} {B : BoxPar Pt X O} {n : Nat}
/-- The parties' code over a layer R, and its simulator over the simulator σ of R. -/
noncomputable def published (Z : Par X' O') (V : View (Pb' × Option O') X' O' Pb X O) (B' : BoxPar Pt X' O') (B : BoxPar Pt X O)
    (R : Res (BH Pt (Req Pt L X O ⊕ Nat) X' O') (BB Pb' O') A C) := (narrow V B.adm).on ((publish Z B').on R)
noncomputable def simPublished (Z : Par X' O') (V : View (Pb' × Option O') X' O' Pb X O) (B' : BoxPar Pt X' O') (back : Pp → O')
    (key : Pb → Pb') (σ : Simu A C (BN Pt (Req Pt L X O ⊕ Nat) X' O' ⊕ SA Pt) (BD Pt (Req Pt L X O ⊕ Nat) X' O' ⊕ (Pb' ⊕ Bool))) :=
  ((((σ.right (Pt × Act Pt) Unit).comp (sim Z B' _ _)).right Empty Empty).comp (simNarrow V _ _)).comp
    ((simShown (Pp := Pp) Z.D back key).right _ _)
/-- **An MPC layer for the standard source with hidden values gives one for the source with public presignatures**, with the
same error. -/
theorem published_layer (H : Shows Z V.f V.pr gen pub D mk₀ F mk π back key) (hV : V.Fits B' B) (hB' : B'.Reads)
    {R : Res (BH Pt (Req Pt L X O ⊕ Nat) X' O') (BB Pb' O') A C} {σ} (hR : Realizes δ R σ ((box B').on (stdSrc gen pub D mk₀ n))) :
    Realizes δ (published Z V B' B R) (simPublished Z V B' back key σ) ((box B).on (preSrc F mk n)) :=
  ((narrow_of V hV (publish_of Z B' hB' hR)).trans ((shown_pre H B'.x0 n).under _)).mono (le_of_eq' (Rat.add_zero δ))
/-- **So a forgery is one in the game with presignatures**, up to δ + n ε. -/
theorem published_pre {Γ : Prg Pt Pb In Nat X O HX HY} {d uY sm} (H : Shows Z V.f V.pr gen pub D mk₀ F mk π back key)
    (hV : V.Fits B' B) (hB' : B'.Reads) (P : Pol Pt) (hc : B.cor = P.cor) (hB : B.Reads) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Pre.Shape Γ d) (h : FinSim Γ F mk d uY sm ε) {R : Res (BH Pt (Req Pt (Lab Nat In) X O ⊕ Nat) X' O') (BB Pb' O') A C} {σ}
    (hR : Realizes δ R σ ((box B').on (stdSrc gen pub D mk₀ n))) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY (published Z V B' B R)) T ≤
      preEuf F vf uY (toPre ((((((simPublished Z V B' back key σ).left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
        (simRun Γ P B _ _)).comp (simPre Γ P mk n sm)).absorb T)) + (δ + n * ε) :=
  engine_pre P B hc hB n hY hε hs h (published_layer H hV hB' hR) vf T

end Frm.Pub
