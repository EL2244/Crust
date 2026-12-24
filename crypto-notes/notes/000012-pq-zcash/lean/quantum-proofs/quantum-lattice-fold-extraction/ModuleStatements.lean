import LatticeFold.ModuleForm
import ShortStatements
/-! Short preimages under ring matrices. The definitions are in LatticeFold/ModuleForm.lean. -/
open scoped Real
open Finset Matrix QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {h : ℕ} [NeZero h] {ν μ : Type} [Fintype ν] [Fintype μ]

/-- Over K[X]/(X^(2h) + 1): conjugation sends X to its inverse and is an involution, cmat B acts on coefficients as B
does on vectors, and its transpose is the matrix of the conjugate transpose. -/
theorem ring_matrices {K : Type} [CommRing K] [Nontrivial K] (B : Matrix ν μ (Neg K h)) :
    AdjoinRoot.root _ * bar (AdjoinRoot.root _ : Neg K h) = 1 ∧ (∀ a : Neg K h, bar (bar a) = a) ∧
    (∀ v, cmat B *ᵥ coef v = coef (B *ᵥ v)) ∧ (cmat B)ᵀ = cmat (adj B) ∧ adj (adj B) = B :=
  ⟨by rw [bar_root, root_xinv], bar_bar, cmat_mulVec B, cmat_adj B, adj_adj B⟩

variable {p : ℕ} [Fact p.Prime] [Fintype (Neg (ZMod p) h)] {σ β : ℝ}
/-- LWE for the coefficient matrices of uniform ring matrices is Module-LWE. -/
theorem module_form (wS : (ν → Neg (ZMod p) h) → ℝ) (D : Matrix ν μ (Neg (ZMod p) h) → (μ × Fin (2 * h) → ZMod p) → ℝ) :
    lweAdv (flat _) cmat (fun s => wS (coef.symm s)) σ D = mlweAdv wS σ fun C u => D (adj C) (coef u) :=
  module_core wS σ D

/-- Short preimages under a uniform ring matrix collapse, under Module-LWE with any distribution of the secret. -/
theorem module_collapse {E X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype X]
    {G : Matrix ν μ (Neg (ZMod p) h) → Type} [∀ B, NormedAddCommGroup (G B)] [∀ B, InnerProductSpace ℂ (G B)]
    [∀ B, FiniteDimensional ℂ (G B)] (r : Reading X Lb (ν × Fin (2 * h)) (μ × Fin (2 * h)) p)
    {wS : (ν → Neg (ZMod p) h) → ℝ} (s0 : ∀ s, 0 ≤ wS s) (s1 : ∑ s, wS s = 1) (hσ : 1 ≤ σ) (hβ : β ≤ p / 8)
    {V : Matrix ν μ (Neg (ZMod p) h) → Lb → X → Prop} (hV : ∀ B l m, V B l m → r.Short (cmat B) β l m)
    {g : ∀ B, Game E (G B) X Lb} (hg : ∀ B, Fair (g B)) {ψ : E} (n : ‖ψ‖ = 1) :
    gap (flat _) V g ψ ≤ mlweAdv wS σ (fun C u => r.red σ β V g ψ (adj C) (coef u)) / xi p σ β ^ 2
      + 4 * (Fintype.card μ * (2 * h)) * Real.exp (-(π ^ 2 * σ ^ 2)) := by
  have := short_collapse r flat_nn (flat_one _) cmat (wS := fun s => wS (coef.symm s)) (fun _ => s0 _)
    ((sum_eqv coef.symm fun _ => rfl).trans s1) hσ hβ hV hg n
  rw [module_form] at this
  simpa using this
end LatticeFold
