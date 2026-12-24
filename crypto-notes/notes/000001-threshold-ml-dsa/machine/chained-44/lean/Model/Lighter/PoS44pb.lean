import Model.Lighter.PoData44pb
import Model.Lighter.Rows44p
import Model.Lighter.Nums44p
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail44pb : tailOk row44p.p2 row44p.L row44p.p2.zb c44pb.e.length c44pb.tail = true := by decide +kernel
theorem sums44pb : c44pb.sumsOk (num44p.κ true) (num44p.τ true) (num44p.f true) (num44p.r true) = true := by decide +kernel
theorem shifts44pb : c44pb.shiftsOk 32768 (num44p.Bt true) (num44p.z true) (num44p.s true) = true := by decide +kernel
theorem signs44pb : (∀ l, 0 ≤ num44p.κ true l ∧ 0 ≤ num44p.τ true l) ∧ 0 ≤ num44p.f true ∧ 0 ≤ num44p.r true ∧ 0 ≤ num44p.z true ∧ 0 ≤ num44p.Bt true ∧ ∀ k, k < 33 → 0 ≤ num44p.s true k := by decide +kernel
end Lighter.Po
