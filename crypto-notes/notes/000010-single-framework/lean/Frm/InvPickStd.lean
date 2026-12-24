import Frm.InvPick
import Frm.InvEcdsa
import Frm.InvVer
namespace Frm.Arr
open Comp Lean.Grind Frm.Inv
variable {K G G₂ In HX HY : Type} [Field K] [Mod K G] [Mod K G₂]
  {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)
  (E : Env a K (V K) (W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
include hv ho hU
/-- **ECDSA with the signer of the standards**, which draws a new nonce on r = 0 or s = 0, on the standard source. -/
theorem ecdsaStd_pick (hd : a.cls.depthOne = false) (g : G) (conv : G → K) (hs : HY → K) {t : Nat} (ht : Fibres u g conv t) :
    GivesStd hf w n E (ecdsaStd u g conv pt hs) (·.1) uY (2 * slotErr u t) :=
  have p : 0 ≤ 2 * slotErr u t := Rat.mul_nonneg (by decide) (slotErr_nonneg u t)
  plain_pick hv ho hf w n E hU (onStd _ (fun _ => rfl) (Nat.succ_pos 1) p (ecdsaStd_hides u g conv pt hs ht)) p
    (fun h => absurd (hd.symm.trans h) nofun) (cls_maps (late_forms u g conv pt hs)) rfl rfl
/-- **The full scheme of Boneh and Boyen with the signer that draws again**, on the standard source. -/
theorem bbStd_std_pick (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) :
    GivesStd hf w n E (bbStd u g₂ pt g sc) (fun v => (v.1, v.2.1)) uY (u.length : Rat)⁻¹ :=
  plain_pick hv ho hf w n E hU (onStd _ (fun _ => rfl) Nat.one_pos (natInv_nonneg _) (bbStd_hides u g₂ pt g sc hu hg))
    (natInv_nonneg _) (fun _ => Nat.le_refl 1) (cls_maps (bbFull_forms u g₂ pt g sc)) rfl rfl
end Frm.Arr
