import Model.Lighter.PoData65a
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail65a : tailOk row65.p1 row65.L row65.p1.zb c65a.e.length c65a.tail = true := by decide +kernel
theorem sums65a : c65a.sumsOk (num65.κ false) (num65.τ false) (num65.f false) (num65.r false) = true := by decide +kernel
theorem shifts65a : c65a.shiftsOk 40960 (num65.Bt false) (num65.z false) (num65.s false) = true := by decide +kernel
theorem signs65a : (∀ l, 0 ≤ num65.κ false l ∧ 0 ≤ num65.τ false l) ∧ 0 ≤ num65.f false ∧ 0 ≤ num65.r false ∧ 0 ≤ num65.z false ∧ 0 ≤ num65.Bt false ∧ ∀ k, k < 33 → 0 ≤ num65.s false k := by decide +kernel
end Lighter.Po
