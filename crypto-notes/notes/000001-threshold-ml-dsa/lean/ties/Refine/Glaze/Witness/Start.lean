import Refine.Glaze.Statement.Parts.Start
namespace Refine.Glaze.Start
open _root_.Glaze (value)

/-- Witness: at each root the value of a constant has this constant as its real part. So constants from 2^-19 to 2.5 lie in Sharp's range for the root, and from 2^-11 on in that for the reciprocal. -/
theorem met (c : ℤ) (j : Fin 256) : (value (fun t => ((Pi.single 0 c : Wide) t : ℝ) / 2 ^ 96) j).re = c / 2 ^ 96 := by
  rw [value, Finset.sum_eq_single 0 (fun k _ h => by simp [Pi.single_eq_of_ne h]) (by simp), Pi.single_eq_same, Fin.val_zero, pow_zero,
    mul_one, Complex.ofReal_re]

end Refine.Glaze.Start
