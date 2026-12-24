import Refine.LargeEngine.Statement.Base
import LargeTables.Statement.Engine.Rings
/-! # The rings against the model LargeTables -/
noncomputable section
namespace Refine.LargeEngine
open large_engine.base (Ring)

/-- **For valid terms, the ring of points modulo N, with its slots, trace, lanes and weights, is a ring of the model,** for each N above 1 that
divides a public modulus other than 2^128, such as 2, 2^17, 2^64 and q. The map φ reduces coordinates modulo N. -/
def Modelled : Prop := ∀ ρ : Ring, ρ ≠ .Huge → ∀ N, 1 < N → N ∣ pub ρ → ∀ t, Valid t →
  ∃ (k : LargeTables.Ring (Fin t.n.val) (Fin t.slots.val)) (φ : Pt ρ →+* k.P) (ι : k.Lane ≃ Fin (lanes ρ)),
    k.N = N ∧ k.w = coords ρ ∧ (∀ y c, k.basis.repr (φ y) c = coord ρ y c) ∧ Function.Surjective φ ∧
    (∀ j, k.pts.x j = φ (pointAt t ρ j)) ∧ (∀ s, k.slots.a s = φ (slotAt ρ s)) ∧
    (∀ y, k.tr (φ y) = traceAt ρ 0 y) ∧ (∀ y b, k.out (φ y) b = outAt ρ (ι b) y) ∧ (∀ x, k.inn x = ∑ b, x b • φ (laneIn ρ (ι b))) ∧
    ∀ S : List (Fin t.n.val), S.Nodup → ∀ z, ∀ i : Fin S.length,
      k.pts.weight (φ z) S.toFinset S[i] = φ (weightAt (S.map fun j : Fin t.n.val => pointAt t ρ j.val) z i)

end Refine.LargeEngine
