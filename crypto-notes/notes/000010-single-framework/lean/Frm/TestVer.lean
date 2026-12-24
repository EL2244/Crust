import Frm.InvEcdsa
import Frm.SigStd
import Frm.UovOil
import Frm.SelLms
/-! Tests of verifiers on data that are not a key, and of the game for the VRF. -/
namespace Frm.Test
open Lean.Grind
variable {K G In HX HY Key Pk Sa Vn U J : Type} [Field K] [Mod K G]

theorem not_a_key [Mod K U] (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (S : Sig.Sigma K K G In HX HY) (V : Sig.Vrf K G In HX HY)
    (O : Oil K Key Pk Sa Vn U G J) {h p : Nat} (ver : Pre.Lms.Ver h p G In HX HY) (m : In) :
    (∀ o, Inv.ecdsaVf (Pt := Unit) g conv pt hs (.slot [] ()) m o = .ret false) ∧
    (∀ o, S.vfShort (Pt := Unit) (.slot [] none) m o = .ret false) ∧ (∀ o, V.vf (Pt := Unit) (.slot [] none) m o = .ret false) ∧
    (∀ o, O.vf (Pt := Unit) (.inr []) m o = .ret false) ∧ ∀ o, Pre.Lms.vf (Pt := Unit) ver (.inr ([], g)) m o = .ret false :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The challenge is void if its input is evaluated, and not otherwise. -/
theorem vrf_bad (V : Sig.Vrf K G In HX HY) (e : G → HX) (uY : List HY) (q m : In) (y : HY) : (V.game e uY).bad q y m ↔ m = q := Iff.rfl

end Frm.Test
