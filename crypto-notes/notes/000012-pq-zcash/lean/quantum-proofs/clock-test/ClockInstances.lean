import Mathlib
import QuerySpread
import SignedWalk
/-! Toy objects that meet the hypotheses of query_step and clock_walk. -/
open Finset
noncomputable section
namespace ClockFunnel

/-- Coordinates 0, 1: the query is at the point, whose cell holds 0 or 1. Coordinates 2, 3: it is elsewhere. -/
abbrev Cell := EuclideanSpace ℂ (Fin 4)
def op (M : Matrix (Fin 4) (Fin 4) ℂ) : Cell →ₗ[ℂ] Cell :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ _).toLinearMap
theorem op_ap (M x i) : op M x i = ∑ j, M i j * x j := rfl
/-- the cell is in the state (1, 3)/√10 -/
def cP := op !![1/10, 3/10, 0, 0; 3/10, 9/10, 0, 0; 0, 0, 1/10, 3/10; 0, 0, 3/10, 9/10]
/-- the cell holds 0 -/
def cV := op !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
/-- the query is at the point -/
def cX := op !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
/-- a phase query -/
def cO : Cell ≃ₗᵢ[ℂ] Cell := .piLpCongrRight 2 fun i => if i = 0 then .neg ℂ else .refl ℂ ℂ
theorem cO_ap (x i) : cO x i = if i = 0 then -x i else x i := by
  by_cases h : i = 0 <;> simp [cO, h]

/-- The hypotheses of query_step hold together with p = 1/10, where the factor √0.37 is below 1, and the query raises
the left side from 0 to 3.24 on a vector with ‖X φ‖² = 10. -/
theorem query_instance : Proj cP ∧ Proj cV ∧ Proj cX ∧ (∀ x, cP (cV (cP x)) = ((1 / 10 : ℝ) : ℂ) • cP x) ∧
    (∀ x, cX (cV x) = cV (cX x)) ∧ (∀ x, cX (cP x) = cP (cX x)) ∧ (∀ x, cX (cO x) = cO (cX x)) ∧
    (∀ x, cV (cO x) = cO (cV x)) ∧ (∀ x, cX x = 0 → cP (cO x) = cO (cP x)) ∧
    ∃ φ, ‖cV (φ - cP φ)‖ ^ 2 = 0 ∧ ‖cV (cO φ - cP (cO φ))‖ ^ 2 = 81 / 25 ∧ ‖cX φ‖ ^ 2 = 10 := by
  refine ⟨⟨fun x y => ?_, fun x => ?_⟩, ⟨fun x y => ?_, fun x => ?_⟩, ⟨fun x y => ?_, fun x => ?_⟩, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x h => ?_, !₂[1, 3, 0, 0], ?_, ?_, ?_⟩
  · simp [cP, PiLp.inner_apply, op_ap, Fin.sum_univ_four, map_ofNat]; ring
  · ext i; fin_cases i <;> simp [cP, op_ap, Fin.sum_univ_four] <;> ring
  · simp [cV, PiLp.inner_apply, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cV, op_ap, Fin.sum_univ_four]
  · simp [cX, PiLp.inner_apply, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cX, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cP, cV, op_ap, Fin.sum_univ_four] <;> ring
  · ext i; fin_cases i <;> simp [cX, cV, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cX, cP, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cX, cO_ap, op_ap, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [cV, cO_ap, op_ap, Fin.sum_univ_four]
  · have a : x 0 = 0 := by simpa [cX, op_ap, Fin.sum_univ_four] using congrArg (· 0) h
    have b : x 1 = 0 := by simpa [cX, op_ap, Fin.sum_univ_four] using congrArg (· 1) h
    ext i; fin_cases i <;> simp [cP, cO_ap, op_ap, Fin.sum_univ_four, a, b]
  · simp [EuclideanSpace.norm_sq_eq, cP, cV, op_ap, Fin.sum_univ_four]; norm_num
  · simp [EuclideanSpace.norm_sq_eq, cP, cV, cO_ap, op_ap, Fin.sum_univ_four]; norm_num
  · simp [EuclideanSpace.norm_sq_eq, cX, op_ap, Fin.sum_univ_four]; norm_num
end ClockFunnel

namespace RealClock
/-- the projector onto the line of v in the plane -/
def line (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (ℝ ∙ v).starProjection
theorem line_proj (v) : Proj (line v) :=
  ⟨(ℝ ∙ v).inner_starProjection_left_eq_right, fun x => Submodule.starProjection_eq_self_iff.2 ((ℝ ∙ v).starProjection_apply_mem x)⟩

/-- The clock operator of length 4000 with two marks and two lines at 45 degrees has an eigen-decomposition, on which
the test accepts with the weights a_L. -/
theorem clock_instance : ∃ (ε : Fin ((4000 + 1) * Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℕ → _) (θ : _),
    Spec 4000 (H {0, 1} 4000 0.001 (line !₂[1, 0]) fun _ => line !₂[1, 1]) ε θ ∧
    ∀ L u, clockTest 4000 L {0, 1} 0.001 (line !₂[1, 0]) (fun _ => line !₂[1, 1]) u = test 4000 L ε θ u := by
  have m : ({0, 1} : Finset ℕ) ⊆ range (4000 + 1) := by simp [insert_subset_iff]
  obtain ⟨ε, θ, s⟩ := spec_ex (line_proj !₂[1, 0]) (P' := fun _ => line !₂[1, 1]) (fun _ => line_proj _) m
    (p := 0.001) (by norm_num) le_rfl
  exact ⟨ε, θ, s, clock_walk (line_proj _) (fun _ => line_proj _) m (by norm_num) le_rfl s⟩
end RealClock
#print axioms ClockFunnel.query_instance
#print axioms RealClock.clock_instance
