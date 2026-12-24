import Quant.TestSum
/-! Two states of the usual registers. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist
open Problems (Y)
attribute [local irreducible] FinSum.funsOn lsum FinSum.pairs

variable (p : Bool → XQ)
noncomputable abbrev reg : Reg XQ Y := usual p false false
theorem sum_reg (f : Bool × J → Rat) : lsum (reg p).uB f =
    lsum (FinSum.univ J) (fun j => f (false, j)) + lsum (FinSum.univ J) fun j => f (true, j) := by
  exact sum_two f
/-- The states that the gate H x H x ... gives on the index, the first bit of the answer and all other bits. -/
def wave (o : Bool) (b : Bool × J) : Rat := sg (o && b.1) * (amp * sg (bit b.2.1))
open Classical in
theorem point (b : (reg p).B) (f : (reg p).B → Rat) : lsum (reg p).uB (fun c => if b = c then f c else 0) = f b :=
  lsum_ite_eq (reg p).nodup ((reg p).all b) f
theorem wave_nrm : (reg p).nrm (wave false) = 1 := by
  refine (sum_reg p fun b => wave false b * wave false b).trans ?_
  have e : ∀ i, lsum (FinSum.univ J) (fun j => wave false (i, j) * wave false (i, j)) = 1 / 2 := fun i => by
    rw [← sum_sq]; exact lsum_congr fun j _ => by simp only [wave, Bool.false_and, sg, Bool.false_eq_true, if_false, Rat.one_mul]
  rw [e, e]; decide +kernel
end MlDsa.Quant.Test
