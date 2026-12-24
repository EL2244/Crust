import QuantumEngine.OneEnergyCorollary
import QuantumEngine.LinearChargedSum
/-! A real function of a symmetric operator is symmetric. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical

theorem fn_sym {X T : E →ₗ[ℂ] E} (hX : X.IsSymmetric) {g : ℝ → ℝ} (h : IsFn X (fun σ => (g σ : ℂ)) T) : T.IsSymmetric :=
  fun x y => by
    rw [← (eb hX).sum_inner_mul_inner, ← (eb hX).sum_inner_mul_inner x]
    refine sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (T x), h.coord hX, h.coord hX, map_mul, Complex.conj_ofReal, inner_conj_symm]; ring
end QueryEngine
