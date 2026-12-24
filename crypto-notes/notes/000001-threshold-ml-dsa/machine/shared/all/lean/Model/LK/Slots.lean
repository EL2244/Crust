import Model.Layer
import Model.Sign.Shift
import Model.LK.SlotsA
/-! Products of polynomials from their values at the powers of om. -/
namespace LK
open Lean.Grind MM Fields E2E
open Sig (NP sumTo)
attribute [local instance] Semiring.natCast Ring.intCast

theorem root_om : Dft.Root (E2E.om : FP) :=
  ⟨omL_pow, fun e h0 h1 x => by
    have := omL_pow_inj e 0 h1 (by omega) (x.trans (Semiring.pow_zero _).symm)
    omega, by decide +kernel, by decide +kernel⟩

/-- The sum over b < n of w_b a_b c_b* from the products of slots. -/
theorem unslot_mul (n : Nat) (w : Nat → FP) (a c : Nat → NP FP) :
    unslot (fun k => sumTo n fun b => w b * slotL k (a b).coeff * slotL ((648 - k) % 648) (c b).coeff)
      = sumTo n fun b => NP.C (w b) * (a b * (c b).conj) :=
  NP.ext_coeff fun m hm => (NP.coeff_ofCoeffs _ hm).trans (root_om.main n w a c hm)
end LK
