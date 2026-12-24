import Frm.KeyEcdsaMove
import Frm.KeyWide
namespace Frm.Key.Ecdsa
open Skel Comp Classical Lean.Grind Frm.Std Frm.Inv Frm.Pub
variable {Pt K G In HX HY A C : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) {δ : Rat}

section late
variable {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat)
  {uY : List HY} (hY : uY ≠ [])
include ht hY
/-- **ECDSA with a late R after a resharing.** -/
theorem reshared {M : Dist (V K)} (hM : Flip K M) (p : PK Pt G) (nw : Pt → Bool) (hQ : ∀ W, Q W → ∃ j ∈ W, P.cor j = false)
    {R : Res (BH Pt (RL Pt (Req Pt (Lab Nat In) (V K) (W K G)) (V K) (V K × W K G)) (V K) (V K × W K G)) (BB (PK Pt G) (V K × W K G)) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on ((masked M p).on
      (stdSrc (alg (Pt := Pt) u g conv pt hs).gen (alg u g conv pt hs).pub (slot u) Inv.mkSlot n)))) (T) :
    forge P true (ecdsaVf g conv pt hs) (scheme (prg g conv pt hs) P uY (reshWide K id P.cor nw Q R)) T ≤
      cma (alg u g conv pt hs) (ecdsaVf g conv pt hs) uY (Ev.toCma
      ((((((((((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) M P.cor nw Q _ _)).right _ _).comp
        (simNarrow (wide K (PK Pt G) _ id) _ _)).comp ((simStdMoved _ nw).right _ _)).left HX HY).right _ _).comp
        (simRun (prg g conv pt hs) P (linBox K P.cor Q) _ _)).comp (simStd (prg g conv pt hs) P Inv.mkSlot some n (sim g pt hs)))).absorb T)) +
      (δ + n * Inv.slotErr u t) :=
  reshare_any_cma p nw Q P hQ hM n hY (Inv.slotErr_nonneg u _) (shape g conv pt hs) (outSim u g conv pt hs ht uY) hR _ T
end late

end Frm.Key.Ecdsa
