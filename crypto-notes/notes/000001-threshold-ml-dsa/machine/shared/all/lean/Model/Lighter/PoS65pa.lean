import Model.Lighter.PoData65pa
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail65pa : tailOk row65p.p1 row65p.L row65p.p1.zb c65pa.e.length c65pa.tail = true := by decide +kernel
theorem sums65pa : c65pa.sumsOk (num65p.κ false) (num65p.τ false) (num65p.f false) (num65p.r false) = true := by decide +kernel
theorem shifts65pa : c65pa.shiftsOk 40960 (num65p.Bt false) (num65p.z false) (num65p.s false) = true := by decide +kernel
theorem signs65pa : (∀ l, 0 ≤ num65p.κ false l ∧ 0 ≤ num65p.τ false l) ∧ 0 ≤ num65p.f false ∧ 0 ≤ num65p.r false ∧ 0 ≤ num65p.z false ∧ 0 ≤ num65p.Bt false ∧ ∀ k, k < 33 → 0 ≤ num65p.s false k := by decide +kernel
end Lighter.Po
