import Aeneas
import Refine.MoulinMajorityFull.Proof.Game.Field
/-! # Arrays of eight words, and the matrix of a product in F_P[Z]/(Z^8 - 7) -/
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std

/-- Word i of an array of eight words. -/
def cell4 (x : Array U64 8#usize) (i : Fin 8) : U64 := x.val.get ⟨i.val, by simp [x.property]⟩
/-- Entry (c, s) of an eight by eight array of words. -/
def cell44 (m : Array (Array U64 8#usize) 8#usize) (c s : Fin 8) : U64 := cell4 (m.val.get ⟨c.val, by simp [m.property]⟩) s
/-- The matrix of the product with the element whose coefficients are a. Entry (c, s) is coefficient c - s mod 8, times 7
where s exceeds c. -/
def matrixOf (a : Fin 8 → Fp) (c s : Fin 8) : Fp := (if s ≤ c then 1 else 7) * a (c - s)
end Refine.MoulinMajorityFull
