import Model.Lighter.PoData87pa
import Model.Lighter.Rows87p
import Model.Lighter.Nums87p
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail87pa : tailOk row87p.p1 row87p.L row87p.p1.zb c87pa.e.length c87pa.tail = true := by decide +kernel
theorem sums87pa : c87pa.sumsOk (num87p.κ false) (num87p.τ false) (num87p.f false) (num87p.r false) = true := by decide +kernel
theorem shifts87pa : c87pa.shiftsOk 57344 (num87p.Bt false) (num87p.z false) (num87p.s false) = true := by decide +kernel
theorem signs87pa : (∀ l, 0 ≤ num87p.κ false l ∧ 0 ≤ num87p.τ false l) ∧ 0 ≤ num87p.f false ∧ 0 ≤ num87p.r false ∧ 0 ≤ num87p.z false ∧ 0 ≤ num87p.Bt false ∧ ∀ k, k < 33 → 0 ≤ num87p.s false k := by decide +kernel
end Lighter.Po
