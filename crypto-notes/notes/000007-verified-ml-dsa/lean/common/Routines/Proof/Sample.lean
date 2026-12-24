import Routines.Proof.Mul
import Routines.Proof.Expand
import Routines.Proof.Sample1
import Routines.Code.Pack
/-! A lemma for SampleInBall. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
theorem coefs_toq {c : Vec} {C : Sig.NP Int} (h : Res c 256 C.coeff) : Coefs c 1 fun _ => toq C :=
  Is.congr h fun k hk => by
    show _ = (coef (toq C) (k % 256)).toNat
    rw [Sig.Polys.coef_toq, Nat.mod_eq_of_lt hk]
end MlDsa.Code
