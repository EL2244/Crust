import Rime.Proof.Lemmas.CommitReveal.IDefs
/-! # The map [A | I] on coefficient vectors -/

open scoped BigOperators Matrix

namespace Rime.Lemmas.Ring
open Common (Fq)
open Common.Smoothing (Rq nega rmul)
open Common.Smoothing (red)
open Rime.Lemmas.CommitReveal.I (bd bd_mulVec red_add)

/-- The coordinates of a vector: l polynomials, then k polynomials. -/
abbrev Ix (k l : ℕ) := (Fin l × Fin 256) ⊕ (Fin k × Fin 256)
/-- k polynomials modulo q, as coefficients. -/
abbrev Vq (k : ℕ) := Fin k × Fin 256 → Fq
/-- A k by l matrix of polynomials modulo q. -/
abbrev Mat (k l : ℕ) := Fin k → Fin l → Rq

variable {k l : ℕ}

/-- The matrix as a map on coefficients. -/
def matA (A : Mat k l) : Matrix (Fin k × Fin 256) (Fin l × Fin 256) Fq :=
  fun p r => nega (A p.1 r.1) p.2 r.2
/-- The matrix [A | I] on coefficients. -/
def barA (A : Mat k l) : Matrix (Fin k × Fin 256) (Ix k l) Fq := Matrix.fromCols (matA A) 1
/-- The map from integer vectors x to [A | I] x modulo q. -/
def Abar (A : Mat k l) : (Ix k l → ℤ) →+ Vq k where
  toFun x := barA A *ᵥ red x
  map_zero' := by
    have : red (0 : Ix k l → ℤ) = 0 := by funext i; simp [red]
    rw [this, Matrix.mulVec_zero]
  map_add' x y := by rw [red_add, Matrix.mulVec_add]
def mulZ (k l : ℕ) (a : Fin 256 → ℤ) : Matrix (Ix k l) (Ix k l) ℤ := Matrix.fromBlocks (bd a) 0 0 (bd a)
/-- The value a on the first block and b on the second. -/
def blk (k l : ℕ) (a b : ℝ) : Ix k l → ℝ := Sum.elim (fun _ => a) (fun _ => b)

@[simp] theorem blk_inl (a b : ℝ) (p) : blk k l a b (.inl p) = a := rfl
@[simp] theorem blk_inr (a b : ℝ) (p) : blk k l a b (.inr p) = b := rfl
theorem blk_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Ix k l) : 0 < blk k l a b i := by
  rcases i with i | i <;> simpa
theorem card_Ix (k l : ℕ) : Fintype.card (Ix k l) = 256 * (l + k) := by simp; ring

theorem Abar_apply (A : Mat k l) (x : Ix k l → ℤ) :
    Abar A x = matA A *ᵥ (fun p => (x (.inl p) : Fq)) + fun p => (x (.inr p) : Fq) := by
  show barA A *ᵥ red x = _
  rw [barA, Matrix.fromCols_mulVec, Matrix.one_mulVec]; rfl

theorem Abar_surjective (A : Mat k l) : Function.Surjective (Abar A) := by
  intro w
  refine ⟨Sum.elim (fun _ => 0) fun p => ((w p).val : ℤ), ?_⟩
  rw [Abar_apply]
  funext p
  have : (fun p : Fin l × Fin 256 => (((0 : ℤ) : ℤ) : Fq)) = 0 := by funext p; simp
  simp only [Sum.elim_inl, Sum.elim_inr, this, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add]
  simp

theorem mulZ_inl (a : Fin 256 → ℤ) (x : Ix k l → ℤ) (p : Fin l × Fin 256) :
    (mulZ k l a *ᵥ x) (.inl p) = rmul a (fun j => x (.inl (p.1, j))) p.2 := by
  rw [mulZ, Matrix.fromBlocks_mulVec, ← bd_mulVec a (fun p => x (.inl p)) p]; simp; rfl
theorem mulZ_inr (a : Fin 256 → ℤ) (x : Ix k l → ℤ) (p : Fin k × Fin 256) :
    (mulZ k l a *ᵥ x) (.inr p) = rmul a (fun j => x (.inr (p.1, j))) p.2 := by
  rw [mulZ, Matrix.fromBlocks_mulVec, ← bd_mulVec a (fun p => x (.inr p)) p]; simp; rfl

end Rime.Lemmas.Ring
