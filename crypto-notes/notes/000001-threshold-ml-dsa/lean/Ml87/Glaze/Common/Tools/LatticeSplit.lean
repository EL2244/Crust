import Ml87.Glaze.Common.Tools.LatticeSum
-- A copy of `Common.Tools.LatticeSplit`, cut to what is used here, with no constant changed.
/-! # Diagonal precisions of independent coordinates -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ## Diagonal precision matrices -/

/-- The diagonal precision of independent coordinates of widths `h`. -/
def diagP (h : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => 1 / h i ^ 2

theorem form_diagP (h x : ι → ℝ) : form (diagP h) x = ∑ i, x i ^ 2 / h i ^ 2 := by
  simp only [form, diagP, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem diagP_symm (h : ι → ℝ) : (diagP h).IsSymm := by
  simp [IsSymm, diagP, diagonal_transpose]

theorem form_diagP_pos {h x : ι → ℝ} (hh : ∀ i, h i ≠ 0) (hx : x ≠ 0) : 0 < form (diagP h) x := by
  rw [form_diagP]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := by simpa using hi
  have hp : ∀ {t : ℝ}, t ≠ 0 → 0 < t ^ 2 := fun ht => lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ht))
  exact sum_pos' (fun j _ => by positivity) ⟨i, mem_univ _, div_pos (hp hxi) (hp (hh i))⟩

theorem dot_symm {P : Matrix ι ι ℝ} (hP : P.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]

/-! ## Widths of at least 1 -/

theorem good_diagP {h : ι → ℝ} (hh : ∀ i, 1 ≤ h i) : Good (diagP h) h :=
  ⟨⟨diagP_symm h, fun _ hx => form_diagP_pos (fun i => (lt_of_lt_of_le one_pos (hh i)).ne') hx⟩,
    fun x => (form_diagP h x).le, hh⟩


end Common.Lattice
