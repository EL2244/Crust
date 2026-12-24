import Moulin.Model.Functions
open Common
noncomputable section
namespace Moulin.Proof
open Polynomial Finset

/-- The root that generates the cubic extension field. -/
abbrev Y : F := AdjoinRoot.root _
/-- The element `a₀ + a₁ Y + a₂ Y²` with given coefficients. -/
abbrev elem : (Fin 3 → Fp) ≃ₗ[Fp] F := coords.symm
instance : Fintype F := .ofEquiv _ elem.toEquiv
theorem elem_eq (a : Fin 3 → Fp) : elem a = ∑ l, a l • Y ^ l.val := by
  rw [show elem a = basis.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [basis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

variable {S : Type} [AddCommGroup S] [Module Fp S] {n : ℕ}
/-- Polynomial `b` of a vector. -/
def poly (v : Vec n S) (b : Fin n) : Fin 256 → S := fun e => v (finProdFinEquiv (b, e))
/-- The transform modulo `P` of each polynomial of a vector, with slot `k` of polynomial `b` at place `256 b + k`. -/
def ntts (v : Vec n S) : Vec n S := fun c => ntt (poly v c.divNat) c.modNat
/-- The inverse of that transform. -/
def intts (w : Vec n S) : Vec n S := fun c => intt (poly w c.divNat) c.modNat
end Moulin.Proof
