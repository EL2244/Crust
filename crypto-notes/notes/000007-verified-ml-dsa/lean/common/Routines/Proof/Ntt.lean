import Routines.Proof.Arith
import Routines.Code.Ntt
import Routines.Math.NttBlock
/-! Lemmas for the transform. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
theorem zetas.eq (k : Nat) (h : k < 256) : rd zetas.data k = Pm.zeta k := by
  have all : ∀ k, k < 256 → rd zetas.data k = Sig.powMod 1753 (Sig.Codec.brv8 k) 8380417 % 8380417 := by
    simp only [Sig.Codec.brv8_eq]; decide +kernel
  rw [all k h, Pm.zeta, Sig.ZP.pow_eq_powMod, Sig.ZP.val_ofNat]; rfl
theorem poly_of_coefs {a : Vec} {p : Nat → Rq} (h : Coefs a 1 p) : Pm.poly (rd a) = p 0 := Pm.poly_of_coef fun j hj => by
  have e : rd a j = (coef (p (j / 256)) (j % 256)).toNat := h.2 j hj
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at e
  rw [e, Int.toNat_of_nonneg (Sig.Polys.coef_range (p 0) j).1]
end MlDsa.Code
