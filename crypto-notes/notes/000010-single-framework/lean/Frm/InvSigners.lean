import Frm.InvStd
import Frm.InvVer
import Frm.InvCurve
namespace Frm.Inv
open Comp Lean.Grind
variable {Pt K F G In HX HY A C : Type} [Field K] [Field F] [Mod K G] {u : List K} (hu : All u) (pt : In → HX)
include hu

/-- **Threshold ECDSA on a curve of order p over a field of q elements**, on any MPC layer for the standard source, with the signer
and the verifier of the standards. -/
theorem ecdsa_std_cma {p q : Nat} [IsCharP K p] (E : Curve F G q) (hl : u.length = p) {g : G} (hg : g ≠ 0) (hs : HY → K) (P : Pol Pt)
    (n : Nat) {uY : List HY} (hY : uY ≠ []) (B : BoxPar Pt (V K) (W K G)) (hc : B.cor = P.cor) (hB : B.Reads) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) (V K) (W K G)) (BB (Pub Pt G Unit) (W K G)) A C} {σ} :
    let D := ecdsaLate u g (E.conv K) pt hs
    let L := ecdsaStd u g (E.conv K) pt hs
    Realizes δ R σ ((box B).on (D.stdSrc (·.1) n)) → ∀ T,
      forge P true (ecdsaVf g (E.conv K) pt hs) (scheme D.std P uY R) T ≤ cma L.alg (ecdsaVf g (E.conv K) pt hs) uY (Ev.toCma
        (((((σ.left HX HY).right _ _).comp (simRun D.std P B _ _)).comp (Std.simStd D.std P mkSlot some n L.sim)).absorb T)) +
        (δ + n * (2 * (((p - 1 : Nat) : Rat)⁻¹ * (2 * ceilDiv q p : Nat)))) := fun h T => by
  have a := ecdsaStd_hides u g _ pt hs (curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg)
  have b := std_cma _ (fun _ => rfl) (Nat.succ_pos 1) (Rat.mul_nonneg (by decide) (slotErr_nonneg u _)) a P n hY B hc hB h
    (ecdsaVf g (E.conv K) pt hs) T
  unfold slotErr at b
  rwa [nz_length hu, hl] at b
end Frm.Inv
