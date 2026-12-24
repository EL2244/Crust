import Shared.Gauss.Lemmas.WhiteoutIDefs

open scoped BigOperators Matrix

namespace Shared.F3.Ring
open Common (Fq)
open Common.Smoothing (Rq nega rmul)
open Common.Smoothing (red)
open Shared.Mldsa.Whiteout.I (red_add)

abbrev Ix (k l : ℕ) := (Fin l × Fin 256) ⊕ (Fin k × Fin 256)
abbrev Vq (k : ℕ) := Fin k × Fin 256 → Fq
abbrev Mat (k l : ℕ) := Fin k → Fin l → Rq

variable {k l : ℕ}

def matA (A : Mat k l) : Matrix (Fin k × Fin 256) (Fin l × Fin 256) Fq :=
  fun p r => nega (A p.1 r.1) p.2 r.2
def barA (A : Mat k l) : Matrix (Fin k × Fin 256) (Ix k l) Fq := Matrix.fromCols (matA A) 1
def Abar (A : Mat k l) : (Ix k l → ℤ) →+ Vq k where
  toFun x := barA A *ᵥ red x
  map_zero' := by
    have : red (0 : Ix k l → ℤ) = 0 := by funext i; simp [red]
    rw [this, Matrix.mulVec_zero]
  map_add' x y := by rw [red_add, Matrix.mulVec_add]
def blk (k l : ℕ) (a b : ℝ) : Ix k l → ℝ := Sum.elim (fun _ => a) (fun _ => b)

@[simp] theorem blk_inl (a b : ℝ) (p) : blk k l a b (.inl p) = a := rfl
@[simp] theorem blk_inr (a b : ℝ) (p) : blk k l a b (.inr p) = b := rfl

theorem Abar_apply (A : Mat k l) (x : Ix k l → ℤ) :
    Abar A x = matA A *ᵥ (fun p => (x (.inl p) : Fq)) + fun p => (x (.inr p) : Fq) := by
  show barA A *ᵥ red x = _
  rw [barA, Matrix.fromCols_mulVec, Matrix.one_mulVec]; rfl

end Shared.F3.Ring
