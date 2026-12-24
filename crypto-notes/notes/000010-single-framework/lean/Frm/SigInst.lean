import Frm.EvInst
import Frm.SigLate
import Frm.SigSeed
namespace Frm.Sig
open Skel Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- (r, z) is valid for y and t in the derived scheme exactly if (r, z + c t) passes the plain test under y + φ t. -/
theorem derived_test (y r : Y) (z t : X) (c : K) : S.φ z = r + smul c y ↔ S.φ (z + smul c t) = r + smul c (y + S.φ t) := by
  rw [S.lin, Mod.smul_add, ← Mod.add_assoc (K := K)]
  refine ⟨fun h => by rw [h], fun h => cancel (K := K) (a := smul c (S.φ t)) ?_⟩
  rw [Mod.add_comm (K := K), h, Mod.add_comm (K := K)]

theorem zero_lin (r : K) : (0 : Y) = 0 + smul r 0 := by
  have : smul r (0 : Y) = 0 := by rw [← Mod.zero_smul (K := K) (0 : Y), ← Mod.mul_smul, show r * 0 = 0 by grind]
  rw [this, Mod.zero_add (K := K)]
theorem lin_com (a : Nat) : Lin K [0, a + 1] fun v : Nat → X => ((S.φ (v (a + 1)), 0) : Y × X) :=
  ⟨fun _ _ r => Prod.ext (S.lin _ _ r) (zero_lin r), fun _ _ h => by rw [h (a + 1) (by simp)]⟩
theorem lin_resp (a : Nat) (c : K) : Lin K [0, a + 1] fun v : Nat → X => ((0, v (a + 1) + smul c (v 0)) : Y × X) :=
  ⟨fun u v r => Prod.ext (zero_lin r) (by
    show _ + _ + smul c (_ + _) = _ + _ + smul r (_ + _)
    rw [Mod.smul_add, Mod.smul_add, Lss.add4 (K := K), ← Mod.mul_smul, ← Mod.mul_smul, show c * r = r * c by grind]),
   fun _ _ h => by rw [h (a + 1) (by simp), h 0 (by simp)]⟩

variable (gen : Dist K) (uK : List K) (chal : HY → K)
/-- Schnorr and EdDSA with random nonces: x ↦ x g. -/
def schnorr (g : Y) (enc : Y → Y → In → HX) : Sigma K K Y In HX HY := ⟨fun x => smul x g, Ev.smul_lin g, gen, uK, enc, chal⟩

end Frm.Sig
