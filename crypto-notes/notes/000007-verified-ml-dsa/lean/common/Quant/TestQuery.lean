import Quant.TestHalf
import Quant.TestIns
/-! One call in superposition decides the parity of two values. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist
open Problems (Y)
attribute [local irreducible] FinSum.funsOn lsum FinSum.pairs
variable (p : Bool → XQ)

/-- The algorithm of Deutsch. -/
noncomputable def parity {Q A : Type} : QP (reg p) Q A Bool := .meas (prep p) fun _ => .qry [] (.meas (out p) .ret)

theorem ip_query (h : XQ → Y) (o : Bool) : ip p o ((reg p).orc h fun b => 1 * wave false b) =
    1 / 2 * (sg (bit (h (p false))) + sg o * sg (bit (h (p true)))) := by
  have e : ∀ i, lsum (FinSum.univ J) (fun j => amp * sg (bit j.1) * ((reg p).orc h fun b => 1 * wave false b) (i, j)) =
      sg (bit (h (p i))) * (1 / 2) := fun i => by
    rw [← sum_sq, ← lsum_mul_left]
    refine lsum_congr fun j _ => ?_
    show amp * sg (bit j.1) * (1 * (sg false * (amp * sg (bit (xorY j.1 (h (p i))))))) = _
    rw [bit_xor, sg_xor, show sg false = 1 from rfl]
    generalize sg (bit j.1) = x, sg (bit (h (p i))) = y
    grind
  rw [ip_eq, e, e]
  generalize sg (bit (h (p false))) = x, sg (bit (h (p true))) = y, sg o = z
  grind
theorem parity_ev (h : XQ → Y) :
    ev h (fun o => ind (o == (bit (h (p false)) ^^ bit (h (p true))))) (parity p) (reg p).v0 = 1 := by
  have v : (reg p).app ((prep p).M ()) (reg p).v0 = fun b => 1 * wave false b := by
    refine (app_prep p _).trans ?_
    unfold Reg.v0; rw [if_pos rfl]
  have n : ∀ o w, (reg p).nrm ((reg p).app ((out p).M o) w) = ip p o w * ip p o w := nrm_out p
  show lsum [()] (fun _ => lsum [false, true] fun o => (reg p).nrm ((reg p).app ((out p).M o)
    ((reg p).orc h ((reg p).app ((prep p).M ()) (reg p).v0))) * ind (o == (bit (h (p false)) ^^ bit (h (p true))))) = 1
  have w : ∀ o, (reg p).nrm ((reg p).app ((out p).M o) ((reg p).orc h ((reg p).app ((prep p).M ()) (reg p).v0))) =
      1 / 2 * (sg (bit (h (p false))) + sg o * sg (bit (h (p true)))) * (1 / 2 * (sg (bit (h (p false))) + sg o * sg (bit (h (p true))))) :=
    fun o => by
      have e := (congrArg (fun z => ip p o ((reg p).orc h z)) v).trans (ip_query p h o)
      exact (n o _).trans (congr (congrArg HMul.hMul e) e)
  simp only [lsum_cons, lsum_nil, w]
  cases bit (h (p false)) <;> cases bit (h (p true)) <;> decide +kernel
end MlDsa.Quant.Test
