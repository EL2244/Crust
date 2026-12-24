import Sylvanite.Spec.Lemmas.Math.Ring.Params
/-!
An integer vector with coefficients below `q / 2` in size is the centred lift of its reduction. `piSlot` sends `incl a
* b` to `pi a * piSlot b` and multiples of `tz` to zero.
-/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Params
variable {P : Params}

/-- An integer vector with coefficients below `q / 2` is the centred lift of its reduction. -/
theorem lift_eq {a : P.Rq} {b : P.Rz} (h : P.red b = a) (hb : ∀ i, 2 * |coeff b i| < P.q) :
    lift a = b := lift_eq_of_cast h hb

/-- One slot, read in `F_p`. -/
noncomputable def piSlot (i : Fin P.s) : P.Rz →+ P.F :=
  AddMonoidHom.mk' (fun a => P.pi (slot P.hN a i)) fun a b => by rw [slot_add, map_add]

theorem piSlot_incl_mul (i) (a : P.Rd) (b : P.Rz) :
    piSlot i (P.incl a * b) = P.pi a * piSlot i b := by
  simp only [piSlot, AddMonoidHom.mk'_apply, incl, slot_incl_mul, map_mul]

theorem piSlot_tz_mul (i) (b : P.Rz) : piSlot i (P.tz * b) = 0 := by
  rw [tz, piSlot_incl_mul, pi_t, zero_mul]

theorem wit_key (c : P.KeyCoins) : c.wit.key = c.k := funext fun b => pi_short P (c.k b)

end Params
end Sylvanite
