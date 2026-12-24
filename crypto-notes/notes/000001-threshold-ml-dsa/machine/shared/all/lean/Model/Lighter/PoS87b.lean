import Model.Lighter.PoData87b
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail87b : tailOk row87.p2 row87.L row87.p2.zb c87b.e.length c87b.tail = true := by decide +kernel
theorem sums87b : c87b.sumsOk (num87.κ true) (num87.τ true) (num87.f true) (num87.r true) = true := by decide +kernel
theorem shifts87b : c87b.shiftsOk 65536 (num87.Bt true) (num87.z true) (num87.s true) = true := by decide +kernel
theorem signs87b : (∀ l, 0 ≤ num87.κ true l ∧ 0 ≤ num87.τ true l) ∧ 0 ≤ num87.f true ∧ 0 ≤ num87.r true ∧ 0 ≤ num87.z true ∧ 0 ≤ num87.Bt true ∧ ∀ k, k < 33 → 0 ≤ num87.s true k := by decide +kernel
end Lighter.Po
