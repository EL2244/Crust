import Frm.StdKeyMix
import Frm.KeyEcdsa
import Frm.InvPre
import Frm.ConWit
namespace Frm.Std
open Skel Skel.Dist Comp Lean.Grind
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (u : List K) {g : G} (conv : G → K) (pt : In → HX) (hs : HY → K)

/-- **The premise holds for ECDSA**, whose records have more coordinates than the key: inv recovers every generated key, with and
without a public R, although no map recovers every record. -/
theorem ecdsa_inverts (hg : g ≠ 0) :
    (let F := Key.Ecdsa.alg (Pt := Pt) u g conv pt hs
     (∀ x0 k, F.gen.Supp k → inv F.gen F.pub x0 (F.pub k) = k) ∧ ∀ f : _ → Inv.V K, ¬ ∀ k, f (F.pub k) = k) ∧
    let F := Inv.ecdsaTwo (Pt := Pt) u g conv pt hs
    (∀ x0 k, F.gen.Supp k → inv F.gen F.pub x0 (F.pub k) = k) ∧ ∀ f : _ → K × K, ¬ ∀ k, f (F.pub k) = k := by
  refine ⟨⟨fun x0 => inv_pub (fun a b ha hb e => ?_) x0, fun f h => ?_⟩, fun x0 => inv_pub (fun a b ha hb e => ?_) x0, fun f h => ?_⟩
  · obtain ⟨x, _, rfl⟩ := supp_map ha
    obtain ⟨y, _, rfl⟩ := supp_map hb
    exact congrArg Key.Ecdsa.key (Con.smul_inj hg (Inv.Pub.key.inj e))
  · exact Field.zero_ne_one (congrArg (·.2.1) ((h (0, 0, 0, 0)).symm.trans (h (0, 1, 0, 0))))
  · obtain ⟨x, _, rfl⟩ := supp_map ha
    obtain ⟨y, _, rfl⟩ := supp_map hb
    exact congrArg (·, 0) (Con.smul_inj hg (Inv.Pub.key.inj e))
  · exact Field.zero_ne_one (congrArg (·.2) ((h (0, 0)).symm.trans (h (0, 1))))
end Frm.Std
