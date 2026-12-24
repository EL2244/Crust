import Whiteout.Proof.Smoothing.Average
import Whiteout.Proof.Smoothing.Certificates
import Whiteout.Proof.Smoothing.Dual
/-! # Smoothing for all centres -/

namespace Whiteout.Smoothing
open Real Finset Matrix MeasureTheory
abbrev Ix := (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)

theorem barA_mulVec (A : Base.Negacyclic.Mat) (x : Ix → Base.Negacyclic.Fq) (k : Fin 6) (i : Fin 256) :
    (barA A *ᵥ x) (k, i) =
      ((∑ l, Base.Negacyclic.rmul (A k l) (fun j => x (Sum.inl (l, j)))) + fun j => x (Sum.inr (k, j))) i := by
  have h := congrFun (Matrix.fromCols_mulVec
    (fun (p : Fin 6 × Fin 256) (l : Fin 5 × Fin 256) => Base.Negacyclic.nega (A p.1 l.1) p.2 l.2 : Matrix _ _ Base.Negacyclic.Fq)
    (1 : Matrix (Fin 6 × Fin 256) (Fin 6 × Fin 256) Base.Negacyclic.Fq) x) (k, i)
  rw [Matrix.one_mulVec] at h
  refine h.trans ?_
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  exact Fintype.sum_prod_type (fun l : Fin 5 × Fin 256 => Base.Negacyclic.nega (A k l.1) i l.2 * x (Sum.inl l))

noncomputable def epsA (A : Base.Negacyclic.Mat) (v1 v2 : ℝ) : ℝ :=
  epsM (barA A) (fun i => dualVar (blocks v1 v2 i))

theorem blocks_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Ix) : 0 < blocks a b i := by
  rcases i with i | i <;> simpa [blocks]

theorem epsA_nonneg (A : Base.Negacyclic.Mat) {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) : 0 ≤ epsA A v1 v2 :=
  (abs_nonneg _).trans (coset_bound (barA A) (blocks_pos h1 h2) 0 0)

theorem smoothing_mean {v1 v2 : ℝ} (h2 : 0 < v2) :
    (∑ A : Base.Negacyclic.Mat, epsA A v1 v2) / (Fintype.card Base.Negacyclic.Mat : ℝ) ≤
      avgBound (th (dualVar v1)) (th (dualVar v2)) := by
  have h := avg_le (th (dualVar v1)) (th (dualVar v2)) (th_nonneg _) (th_nonneg _)
    (one_le_th_zero (dualVar_pos h2))
  have e : ∀ A : Base.Negacyclic.Mat, epsA A v1 v2 = _ := fun A => epsM_blocks (barA A) v1 v2
  simp only [e]
  exact h

theorem pow_split : (1 / 2 ^ 440 : ℝ) = 1 / 2 ^ 200 * (1 / 2 ^ 240) := by
  rw [div_mul_div_comm, one_mul, ← pow_add]

open Classical in
theorem smoothing_markov {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2)
    (hb : avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ 440) :
    (#{A : Base.Negacyclic.Mat | ¬ epsA A v1 v2 ≤ 1 / 2 ^ 240} : ℝ) / (Fintype.card Base.Negacyclic.Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  markov_generic (fun A => epsA A v1 v2) (fun A => epsA_nonneg A h1 h2)
    (fun A => epsA A v1 v2 ≤ 1 / 2 ^ 240) (b := 1 / 2 ^ 240) (by positivity) (fun _ h => h)
    (((smoothing_mean (v1 := v1) h2).trans hb).trans_eq pow_split)

theorem dual_barA (A : Base.Negacyclic.Mat) :
    (∀ ξ : Ix → ℝ, (∀ x : Ix → ℤ, barA A *ᵥ red x = 0 → ∃ n : ℤ, ∑ i, ξ i * x i = n) ↔
      ∃ p, ξ = dualVec (barA A) p) ∧ Function.Injective (dualVec (barA A)) :=
  ⟨mem_dual_iff _, dualVec_injective _⟩

end Whiteout.Smoothing
