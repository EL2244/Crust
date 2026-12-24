import Model.Lighter.PoData44a
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail44a : tailOk row44.p1 row44.L row44.p1.zb c44a.e.length c44a.tail = true := by decide +kernel
theorem sums44a : c44a.sumsOk (num44.κ false) (num44.τ false) (num44.f false) (num44.r false) = true := by decide +kernel
theorem shifts44a : c44a.shiftsOk 32768 (num44.Bt false) (num44.z false) (num44.s false) = true := by decide +kernel
theorem signs44a : (∀ l, 0 ≤ num44.κ false l ∧ 0 ≤ num44.τ false l) ∧ 0 ≤ num44.f false ∧ 0 ≤ num44.r false ∧ 0 ≤ num44.z false ∧ 0 ≤ num44.Bt false ∧ ∀ k, k < 33 → 0 ≤ num44.s false k := by decide +kernel
end Lighter.Po
