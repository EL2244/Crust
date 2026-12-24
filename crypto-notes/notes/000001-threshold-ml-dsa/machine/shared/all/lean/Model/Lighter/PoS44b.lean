import Model.Lighter.PoData44b
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail44b : tailOk row44.p2 row44.L row44.p2.zb c44b.e.length c44b.tail = true := by decide +kernel
theorem sums44b : c44b.sumsOk (num44.κ true) (num44.τ true) (num44.f true) (num44.r true) = true := by decide +kernel
theorem shifts44b : c44b.shiftsOk 32768 (num44.Bt true) (num44.z true) (num44.s true) = true := by decide +kernel
theorem signs44b : (∀ l, 0 ≤ num44.κ true l ∧ 0 ≤ num44.τ true l) ∧ 0 ≤ num44.f true ∧ 0 ≤ num44.r true ∧ 0 ≤ num44.z true ∧ 0 ≤ num44.Bt true ∧ ∀ k, k < 33 → 0 ≤ num44.s true k := by decide +kernel
end Lighter.Po
