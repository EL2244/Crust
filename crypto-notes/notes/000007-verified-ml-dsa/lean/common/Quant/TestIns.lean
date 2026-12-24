import Quant.TestWave
/-! Two instruments on the usual registers. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist
open Problems (Y)
attribute [local irreducible] FinSum.funsOn lsum FinSum.pairs
variable (p : Bool → XQ)

open Classical in
theorem app_prep (v : (reg p).V) : (reg p).app (fun b c => if (reg p).b0 = c then wave false b else 0) v =
    fun b => v (reg p).b0 * wave false b := funext fun b =>
  (lsum_congr fun c _ => by
    by_cases e : (reg p).b0 = c
    · exact (congrArg (· * v c) (if_pos e)).trans ((Rat.mul_comm ..).trans (if_pos e).symm)
    · exact (congrArg (· * v c) (if_neg e)).trans ((Rat.zero_mul _).trans (if_neg e).symm)).trans (point p (reg p).b0 fun c => v c * wave false b)
open Classical in
noncomputable def prep : Ins (reg p) Unit where
  l := [()]
  M _ b c := if (reg p).b0 = c then wave false b else 0
  le v := by
    rw [lsum_cons, lsum_nil, Rat.add_zero]
    refine Rat.le_trans (le_of_eq' ((congrArg (reg p).nrm (app_prep p v)).trans ((Reg.nrm_smul (R := reg p) _ (wave false)).trans
      ((congrArg (_ * ·) (wave_nrm p)).trans (Rat.mul_one _))))) ?_
    exact le_lsum_of_mem (f := fun b => v b * v b) (fun _ _ => sq_nn _) ((reg p).all _)
noncomputable def ip (o : Bool) (v : (reg p).V) : Rat := lsum (reg p).uB fun c => wave o c * v c
open Classical in
theorem nrm_out (o : Bool) (v : (reg p).V) :
    (reg p).nrm ((reg p).app (fun b c => if (reg p).b0 = b then wave o c else 0) v) = ip p o v * ip p o v := by
  refine Eq.trans (lsum_congr fun b _ => ?_) (point p (reg p).b0 fun _ => ip p o v * ip p o v)
  unfold Reg.app
  by_cases e : (reg p).b0 = b
  · simp only [if_pos e]; rfl
  · simp only [if_neg e, Rat.zero_mul, lsum_zero]
theorem ip_eq (o : Bool) (v : (reg p).V) : ip p o v = lsum (FinSum.univ J) (fun j => amp * sg (bit j.1) * v (false, j)) +
    sg o * lsum (FinSum.univ J) fun j => amp * sg (bit j.1) * v (true, j) := by
  refine (sum_reg p fun c => wave o c * v c).trans ?_
  rw [← lsum_mul_left]
  refine congr (congrArg HAdd.hAdd (lsum_congr fun j _ => ?_)) (lsum_congr fun j _ => ?_)
  · simp only [wave, Bool.and_false, sg, Bool.false_eq_true, if_false, Rat.one_mul]
  · simp only [wave, Bool.and_true, Rat.mul_assoc]
open Classical in
noncomputable def out : Ins (reg p) Bool where
  l := [false, true]
  M o b c := if (reg p).b0 = b then wave o c else 0
  le v := by
    rw [lsum_cons, lsum_cons, lsum_nil, nrm_out, nrm_out, ip_eq, ip_eq]
    have a := bessel _ _ (fun j => v (false, j)) sum_sq
    have b := bessel _ _ (fun j => v (true, j)) sum_sq
    refine Rat.le_trans ?_ (le_of_eq' (sum_reg p fun b => v b * v b).symm)
    have e : ∀ x y s t : Rat, 2 * (x * x) ≤ s → 2 * (y * y) ≤ t →
        (x + 1 * y) * (x + 1 * y) + ((x + -1 * y) * (x + -1 * y) + 0) ≤ s + t := fun x y s t h h' => by grind
    exact e _ _ _ _ a b
end MlDsa.Quant.Test
