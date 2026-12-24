import Model.Lighter.Sim
import Model.Lighter.Rows
import Model.Smooth.Budget
/-! The check of the rounding noise of a row. -/
namespace Lighter.Br
open Sig Sm
def ws (R : Row) (f n : Nat) : List Nat := Gauss.chainA (rule (R.sq f n)).1 (rule (R.sq f n)).2
def okAt (R : Row) (f n : Nat) : Bool :=
  decide (1 ≤ (rule (R.sq f n)).1) && Gauss.okc (ws R f n) && decide (Gauss.supp (ws R f n) ≤ 2 ^ 56) &&
  decide (Gauss.sq (ws R f n) = sqSum (rule (R.sq f n)).1 + (rule (R.sq f n)).2 ^ 2) &&
  decide ((R.part n).al * R.L * 𝐩ₙ ^ 2 ≤ R.tEq f n * (R.part n).G) && decide (R.tEq f n ≤ 2 ^ 110)
def xAtt (R : Row) (f : Nat) : Nat := R.d1 * Gauss.xs (ws R f 0) f + R.d2 * Gauss.xs (ws R f R.d1) f
def wideOk (R : Row) (f : Nat) : Bool := okAt R f 0 && okAt R f R.d1 && decide (xAtt R f < 2 ^ 300) &&
  decide (2 ^ 83 * 2 ^ 300 ≤ (2 ^ 83 + 3) * (2 ^ 300 - xAtt R f))
theorem chk65 : ∀ f, f < 63 → wideOk row65 (f + 1) = true := by decide +kernel
theorem chk65p : ∀ f, f < 63 → wideOk row65p (f + 1) = true := by decide +kernel
theorem chk87 : ∀ f, f < 63 → wideOk row87 (f + 1) = true := by decide +kernel
theorem chk44 : ∀ f, f < 63 → wideOk row44 (f + 1) = true := by decide +kernel
end Lighter.Br
