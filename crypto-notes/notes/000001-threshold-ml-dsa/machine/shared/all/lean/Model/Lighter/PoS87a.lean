import Model.Lighter.PoData87a
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail87a : tailOk row87.p1 row87.L row87.p1.zb c87a.e.length c87a.tail = true := by decide +kernel
theorem sums87a : c87a.sumsOk (num87.κ false) (num87.τ false) (num87.f false) (num87.r false) = true := by decide +kernel
theorem shifts87a : c87a.shiftsOk 57344 (num87.Bt false) (num87.z false) (num87.s false) = true := by decide +kernel
theorem signs87a : (∀ l, 0 ≤ num87.κ false l ∧ 0 ≤ num87.τ false l) ∧ 0 ≤ num87.f false ∧ 0 ≤ num87.r false ∧ 0 ≤ num87.z false ∧ 0 ≤ num87.Bt false ∧ ∀ k, k < 33 → 0 ≤ num87.s false k := by decide +kernel
end Lighter.Po
