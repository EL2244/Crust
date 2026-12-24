import Model.Lighter.PoData65pb
import Model.Lighter.Rows
import Model.Lighter.Nums
/-! Tail, sums and shifts. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem tail65pb : tailOk row65p.p2 row65p.L row65p.p2.zb c65pb.e.length c65pb.tail = true := by decide +kernel
theorem sums65pb : c65pb.sumsOk (num65p.κ true) (num65p.τ true) (num65p.f true) (num65p.r true) = true := by decide +kernel
theorem shifts65pb : c65pb.shiftsOk 49152 (num65p.Bt true) (num65p.z true) (num65p.s true) = true := by decide +kernel
theorem signs65pb : (∀ l, 0 ≤ num65p.κ true l ∧ 0 ≤ num65p.τ true l) ∧ 0 ≤ num65p.f true ∧ 0 ≤ num65p.r true ∧ 0 ≤ num65p.z true ∧ 0 ≤ num65p.Bt true ∧ ∀ k, k < 33 → 0 ≤ num65p.s true k := by decide +kernel
end Lighter.Po
