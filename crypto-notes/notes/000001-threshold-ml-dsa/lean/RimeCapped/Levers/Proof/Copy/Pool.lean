import RimeCapped.Proof.Copy.Noised
import RimeCapped.Levers.Proof.Copy.Worth
/-! # The pool and the vectors of slots, read from standard normal vectors -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open scoped ENNReal MatrixOrder
variable {ρ : Row} {κ : Choice}

/-- The pool at the books b, and the vector of an open slot, from standard normal vectors. -/
def poolOf (x : Centre) (b : Books ρ) (ξ : Centre) : Centre := (noised ((part1 ρ).left b) x.1 ξ.1, noised ((part2 ρ).left b) x.2 ξ.2)
def slotOf (ρ : Row) (x ω : Centre) : Centre := (noised ((part1 ρ).p • 1) x.1 ω.1, noised ((part2 ρ).p • 1) x.2 ω.2)
theorem measurable_poolOf (x : Centre) (b : Books ρ) : Measurable (poolOf x b) :=
  ((measurable_noised _ _).comp measurable_fst).prodMk ((measurable_noised _ _).comp measurable_snd)
theorem measurable_slotOf (x : Centre) : Measurable (slotOf ρ x) :=
  ((measurable_noised _ _).comp measurable_fst).prodMk ((measurable_noised _ _).comp measurable_snd)
theorem poolOf_empty (F : Fit ρ κ) (x ξ : Centre) : poolOf x (.empty : Books ρ) ξ = noisy ρ x ξ := by
  rw [poolOf, Part.left_empty, Part.left_empty, noised_smul_one F.part1.pool, noised_smul_one F.part2.pool]; rfl
end RimeCapped.Levers
