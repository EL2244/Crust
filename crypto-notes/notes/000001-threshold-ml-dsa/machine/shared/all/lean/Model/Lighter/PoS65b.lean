import Model.Lighter.PoData65b
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail65b : tailOk row65.p2 row65.L row65.p2.zb c65b.e.length c65b.tail = true := by decide +kernel
theorem sums65b : c65b.sumsOk (num65.κ true) (num65.τ true) (num65.f true) (num65.r true) = true := by decide +kernel
theorem shifts65b : c65b.shiftsOk 49152 (num65.Bt true) (num65.z true) (num65.s true) = true := by decide +kernel
theorem signs65b : (∀ l, 0 ≤ num65.κ true l ∧ 0 ≤ num65.τ true l) ∧ 0 ≤ num65.f true ∧ 0 ≤ num65.r true ∧ 0 ≤ num65.z true ∧ 0 ≤ num65.Bt true ∧ ∀ k, k < 33 → 0 ≤ num65.s true k := by decide +kernel
end Lighter.Po
