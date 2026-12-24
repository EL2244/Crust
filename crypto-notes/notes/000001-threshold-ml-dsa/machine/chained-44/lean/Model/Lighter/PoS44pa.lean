import Model.Lighter.PoData44pa
import Model.Lighter.Rows44p
import Model.Lighter.Nums44p
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail44pa : tailOk row44p.p1 row44p.L row44p.p1.zb c44pa.e.length c44pa.tail = true := by decide +kernel
theorem sums44pa : c44pa.sumsOk (num44p.κ false) (num44p.τ false) (num44p.f false) (num44p.r false) = true := by decide +kernel
theorem shifts44pa : c44pa.shiftsOk 32768 (num44p.Bt false) (num44p.z false) (num44p.s false) = true := by decide +kernel
theorem signs44pa : (∀ l, 0 ≤ num44p.κ false l ∧ 0 ≤ num44p.τ false l) ∧ 0 ≤ num44p.f false ∧ 0 ≤ num44p.r false ∧ 0 ≤ num44p.z false ∧ 0 ≤ num44p.Bt false ∧ ∀ k, k < 33 → 0 ≤ num44p.s false k := by decide +kernel
end Lighter.Po
