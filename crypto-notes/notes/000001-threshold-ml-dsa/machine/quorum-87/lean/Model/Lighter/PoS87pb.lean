import Model.Lighter.PoData87pb
import Model.Lighter.Rows87p
import Model.Lighter.Nums87p
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail87pb : tailOk row87p.p2 row87p.L row87p.p2.zb c87pb.e.length c87pb.tail = true := by decide +kernel
theorem sums87pb : c87pb.sumsOk (num87p.κ true) (num87p.τ true) (num87p.f true) (num87p.r true) = true := by decide +kernel
theorem shifts87pb : c87pb.shiftsOk 65536 (num87p.Bt true) (num87p.z true) (num87p.s true) = true := by decide +kernel
theorem signs87pb : (∀ l, 0 ≤ num87p.κ true l ∧ 0 ≤ num87p.τ true l) ∧ 0 ≤ num87p.f true ∧ 0 ≤ num87p.r true ∧ 0 ≤ num87p.z true ∧ 0 ≤ num87p.Bt true ∧ ∀ k, k < 33 → 0 ≤ num87p.s true k := by decide +kernel
end Lighter.Po
