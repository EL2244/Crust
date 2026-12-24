import Ml87.Glaze.Common.Smoothing.Proof.DualLattice
import Ml87.Glaze.Common.Smoothing.Proof.Average
import Ml87.Glaze.Common.Smoothing.Proof.Sound
-- A copy of a part of `Common.Smoothing.Proof.Kernel` at the constants of ML-DSA-87.
/-! # Coordinates and the map [A | I] -/
namespace Common.Smoothing
open Real Finset Matrix MeasureTheory

/-- The coordinates of `R^7 × R^8`. -/
abbrev Ix := (Fin 7 × Fin 256) ⊕ (Fin 8 × Fin 256)

/-- `barA A` is `[A | I]` on coefficient vectors. -/
theorem barA_mulVec (A : Mat) (x : Ix → Fq) (k : Fin 8) (i : Fin 256) :
    (barA A *ᵥ x) (k, i) =
      ((∑ l, rmul (A k l) (fun j => x (Sum.inl (l, j)))) + fun j => x (Sum.inr (k, j))) i := by
  have h := congrFun (Matrix.fromCols_mulVec
    (fun (p : Fin 8 × Fin 256) (l : Fin 7 × Fin 256) => nega (A p.1 l.1) p.2 l.2 : Matrix _ _ Fq)
    (1 : Matrix (Fin 8 × Fin 256) (Fin 8 × Fin 256) Fq) x) (k, i)
  rw [Matrix.one_mulVec] at h
  refine h.trans ?_
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  exact Fintype.sum_prod_type (fun l : Fin 7 × Fin 256 => nega (A k l.1) i l.2 * x (Sum.inl l))

theorem blocks_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Ix) : 0 < blocks a b i := by
  rcases i with i | i <;> simpa [blocks]

theorem card_rows : Fintype.card (Fin 8 × Fin 256) = 2048 := by simp

end Common.Smoothing
