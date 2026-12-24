import Routines.Proof.Arith
import Routines.Code.Ntt
import Routines.Code.Pack
/-! The product by 2^13. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf
open MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
open Classical
theorem times_8192 (a : Rq) (j : Nat) : coef (a * 8192) j = coef a j * 8192 % 8380417 := by
  have e : (a * 8192).coeff j = a.coeff j * 8192 := by
    rw [Sig.NP.coeff, Lean.Grind.CommSemiring.mul_comm _ (8192 : Rq), Sig.NP.ofNat_eq, Sig.NP.C_mul_f,
      Lean.Grind.CommSemiring.mul_comm (8192 : Sig.Fq)]; rfl
  have c : (8192 : Sig.Fq).val = 8192 := by decide +kernel
  rw [coef, e, Sig.ZP.val_mul, c, coef]; omega
end MlDsa.Code
