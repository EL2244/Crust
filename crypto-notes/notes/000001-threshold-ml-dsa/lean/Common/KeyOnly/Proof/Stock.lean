import Common.KeyOnly.Statement.Stock
import Common.KeyOnly.Proof.Top
import Common.Hops.Main
import Common.LowBits.Main
/-! # The classical bound: proof -/
noncomputable section
namespace Common.KeyOnly
theorem toStock : ToStock := by
  intro F C good l κ y A q N w L M pre S ok close hκ ratio hε light sends calls hL hL' hy n n' bound
  have low := ((LowBits.Main.forStockKeys L hL hL').1 pre S M (LowBits.silent .rom (toNma F A))).1
  have key := LowBits.Main.keyOnly .rom true Stock.key L (toNma F A)
  have near := ordinary F C Stock.key good l κ y A (.counted q) N w ok close hκ ratio hε light sends
    ((Hop.meets _ _ _ _ _).1 _ q fun _ => calls) hy (le_trans (mul_le_mul_of_nonneg_left ?_ hκ) bound)
  · have pos : 0 ≤ chain l y + spoilt F good + n' * C.Q * C.ε := by
      have := (tangent ok hy).1; have : 0 ≤ spoilt F good := ENNReal.toReal_nonneg
      positivity
    simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul] at near
    exact (Real.sqrt_le_sqrt_iff pos).1 near
  · rw [key]
    refine add_le_add_left (add_le_add low (le_of_eq ?_)) _
    simp only [Gains.counted, Nat.cast_one, one_mul, n]; ring
end Common.KeyOnly
