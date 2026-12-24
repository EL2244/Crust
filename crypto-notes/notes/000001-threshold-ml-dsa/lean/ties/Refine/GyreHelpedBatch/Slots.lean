import Refine.GyreHelped.Proof.KeyShares
import GyreHelped.Engine.Statement.KeyCircuit
import Common.Tools.Ring
/-! # The slot structure of the crate's lock field

The basis is `1, Z, …, Z¹⁰`. Slot `p` of FIPS 204's transform stands at element `28 + p` of a key, `Σ̂ₚ` holds the values of `8 s₁` and `16 A s₁`
there, and the weights are the powers of the slot's root. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Common _root_.GyreHelped _root_.GyreHelped.Engine Refine.GyreHelped

/-- The coordinates, as a linear equivalence. -/
def coordinates : F11 ≃ₗ[Fq] (Fin 11 → Fq) where
  toFun := coords
  invFun := elem
  map_add' := coords_add
  map_smul' := coords_smul
  left_inv := elem_coords
  right_inv := coords_elem
/-- The element of a key at slot `p`. -/
def slotOf (p : Fin 256) : Fin 284 := ⟨28 + p, by omega⟩
/-- The crate's slot structure. -/
@[reducible] def slots : Key.Slots lock where
  d := 11
  basis := .ofEquivFun coordinates
  slot := slotOf
  base A := LinearMap.pi fun p => LinearMap.proj (slotOf p) ∘ₗ pack ∘ₗ
    LinearMap.prod 0 (LinearMap.prod (8 • LinearMap.id) (16 • Mat.lin A))
  weight k p := Fips204.Ntt.root p ^ (k : ℕ)
  sigma_eq A s K k := by
    rw [Layer.sigma, Layer.dot, sum_slots _ fun a h => by rw [column_eq, dif_pos h, mul_zero]]
    refine sum_congr rfl fun a _ => ?_
    rw [column_eq, dif_neg (by simp), mul_smul_comm]
    simp only [Nat.add_sub_cancel_left]
    rfl
end Refine.GyreHelpedBatch
