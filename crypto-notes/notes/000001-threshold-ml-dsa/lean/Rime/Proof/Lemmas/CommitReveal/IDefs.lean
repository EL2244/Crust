import Rime.Proof.Lemmas.Hints.Defs
import Rime.Proof.Lemmas.Smoothing.Avg

open scoped BigOperators Matrix

namespace Rime.Lemmas.CommitReveal.I
open Common (Fq)
open Common.Smoothing (Mat nega rmul)
open Common.Smoothing (barA red)

def bd {R K : Type} [DecidableEq R] [CommRing K] (a : Fin 256 → K) :
    Matrix (R × Fin 256) (R × Fin 256) K := fun p p' => if p.1 = p'.1 then nega a p.2 p'.2 else 0

theorem red_add {ι : Type} (x y : ι → ℤ) : red (x + y) = red x + red y := by
  funext i; simp [red]

theorem bd_mulVec {R K : Type} [Fintype R] [DecidableEq R] [CommRing K] (a : Fin 256 → K)
    (x : R × Fin 256 → K) (p : R × Fin 256) :
    (bd a *ᵥ x) p = rmul a (fun j => x (p.1, j)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, bd, rmul, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end Rime.Lemmas.CommitReveal.I
