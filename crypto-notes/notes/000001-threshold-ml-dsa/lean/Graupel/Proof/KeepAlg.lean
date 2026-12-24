import Graupel.Proof.BindBasis
import Graupel.Proof.BindSlot
import Graupel.Proof.KeepSpec
import Graupel.Proof.RangeWitBase
noncomputable section
namespace Graupel.Proof.Keep
open Classical Finset Function Polynomial
open Graupel.Reshare.Range (chance Under)
open Graupel (RQ)
open Graupel.Proof.Bind (Multiple Shares coefs ofCoefs_coefs coefs_red)
open Graupel.Proof.Weights (Drawn decode eps)

theorem red_centre (x : RQ) : ringElement (centre x) = x := ofCoefs_coefs x
theorem norm_centre (v : Coefficients) : Bind.norm (centre (ringElement v)) ≤ Bind.norm v := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun k _ => sq_le_sq.2 ?_)
  have := ZMod.natAbs_min_of_le_div_two Q (centre (ringElement v) k) (v k) (by rw [centre, ZMod.coe_valMinAbs, coefs_red])
    (ZMod.natAbs_valMinAbs_le _)
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast this

end Graupel.Proof.Keep
