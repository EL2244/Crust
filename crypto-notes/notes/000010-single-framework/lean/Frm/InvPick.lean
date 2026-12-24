import Frm.InvStd
import Frm.ArrKey
namespace Frm.Arr
open Lean.Grind Frm.Inv
variable {K G G₂ Ky Pk In Out HX HY : Type} [Field K] [Mod K G] [Mod K G₂]
  {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)
  (E : Env a K (V K) (W K G)) {uY : List HY} (hU : uY ≠ [])

/-- The configuration with the program of D on the standard source realizes the plain algorithm, with error ε for each slot:
for a random key, and key by key with the same simulator. -/
abbrev GivesStd {D : Inv.Cls Ky Pk Unit In (V K) (W K G) HX HY} (L : Inv.Plain D Out) (key : V K → Ky) (uY : List HY) (ε : Rat) : Prop :=
  Gives a hf w E D.std uY (D.stdSrc key n) (n * ε) (Std.simStd D.std (target a w) mkSlot some n L.sim)
    ((L.alg (Pt := Fin a.N)).res (target a w) true uY) ∧
  let F := (L.alg (Pt := Fin a.N)).stored D.kval key
  ∀ x, F.gen.Supp x → Gives a hf w E D.std uY (Std.stdSrc (.pure x) F.pub (fun x => (D.slot (key x)).map (·.2)) mkSlot n) (n * ε)
    (Std.simStd D.std (target a w) mkSlot some n L.sim) ((F.at x).res (target a w) true uY)
include hv ho hU
theorem plain_pick {D : Inv.Cls Ky Pk Unit In (V K) (W K G) HX HY} {L : Inv.Plain D Out} {key ε} (h : OnStd L key ε) (hε : 0 ≤ ε)
    (hd : a.cls.depthOne = true → D.d ≤ 1) (hm : Key.Maps (D.prg (Pt := Fin a.N)) (Lin K)) (h0 : D.o0 = 0) (hx : D.x0 = 0) :
    GivesStd hf w n E L key uY ε :=
  have fits : Fits a K (Lin K) (D.std (Pt := Fin a.N)) := ⟨ho.symm, fun c s p m v vs => by
    have : D.d ≤ (v :: vs).length := Nat.le_trans (hd c) (Nat.succ_le_succ (Nat.zero_le _))
    simp only [Cls.std, if_pos this]; rfl, fun s p m vs => by
    simp only [Cls.std]; split
    · exact fun _ e => nomatch e
    · exact hm s p m vs, h0⟩
  ⟨gives hv fits (hx ▸ (h _ (target a w) n uY hU).2),
   fun _ k => gives_key hv hf w E n hU hε fits (std_shape D) (h _ (target a w) n uY hU).1 k⟩
variable {u : List K} (pt : In → HX)
/-- **BBS+ with a stored inverse**, depth one, on the standard source. -/
theorem bbsOne_std_pick (g₂ : G₂) (B : In → HY → G) (H : G) : GivesStd hf w n E (bbsPlus u g₂ pt B H) (·.1) uY 0 :=
  plain_pick hv ho hf w n E hU (bbsOne_std pt g₂ B H) Rat.le_refl (fun _ => Nat.le_refl 1) (cls_lin fun _ _ _ _ vs _ s h => by
    match vs, h with
    | [], h => cases h; exact oneMap_lin _ _ s) rfl rfl
variable (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0)
include hu hg
/-- **BBS+ and BBS**, depth two, on the standard source. -/
theorem bbs_std_pick (hd : a.cls.depthOne = false) (B : In → HY → K → G) : GivesStd hf w n E (bbs u g₂ pt B) (·.1) uY 0 :=
  plain_pick hv ho hf w n E hU (bbs_std pt hu hg B) Rat.le_refl (fun h => absurd (hd.symm.trans h) nofun) (cls_maps (bbs_forms u g₂ pt B)) rfl rfl
/-- **Weak Boneh-Boyen and Dodis-Yampolskiy**, depth one, on the standard source. -/
theorem bb_std_pick (g : G) (sc : In → HY → K) : GivesStd hf w n E (bb u g₂ pt g sc) (·.1) uY 0 :=
  plain_pick hv ho hf w n E hU (bb_std pt hu hg g sc) Rat.le_refl (fun _ => Nat.le_refl 1) (cls_maps (bb_forms u g₂ pt g sc)) rfl rfl
end Frm.Arr
