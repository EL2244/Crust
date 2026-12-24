import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Facts
/-! # The game with one party: a true upload gives a fine table

The static claim serves, for a committee of T parties in which party 0 alone is honest. One point lies on a line through
each value at 0, so the claim on shares asks nothing there. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Polynomial
open Graupel.Keygen.Whole (honest uploaded places group)
open Graupel.Keygen.Checks (Upload OnPoly)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group

theorem line {p T : ℕ} [Nontrivial (ZMod p)] (two : 2 ≤ T) (a : ZMod p) (y : ℕ → ZMod p) {H : Finset ℕ} (one : ∀ i ∈ H, i = 1) :
    OnPoly T H a y := by
  refine ⟨C (y 1 - a) * X + C a, degree_linear_le.trans_lt (by exact_mod_cast two), by simp, fun i hi => ?_⟩
  rw [one i hi]; simp
theorem facts : Facts := fun T N P κ f R v two most bounded free table h => by
  have fit : Keygen.Whole.Fit T T (others T 0) := by
    refine ⟨le_rfl, most, (card_lt_card (t := {j : Party | j.val < T}) ⟨fun j e => ?_, fun e => ?_⟩).trans_le ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 e).2.1⟩
    · exact (mem_filter.1 (e (mem_filter.2 ⟨mem_univ 0, show 0 < T by omega⟩))).2.2 rfl
    · rw [Fin.card_filter_val_lt]; omega
  refine Keygen.Whole.facts T T (others T 0) P κ f R ((Keygen.Whole.real κ f).start T univ R) v fit bounded free table fun e => h ?_
  refine e.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨l, e⟩ => (e fun j => ?_).elim)))
  have : Fact (1 < Keygen.Checks.primeQ l) := ⟨(by decide : ∀ l, 1 < Keygen.Checks.primeQ l) l⟩
  refine line two _ _ fun i hi => ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
  have := (mem_filter.1 hk).2
  by_cases z : k = 0
  · rw [z]; rfl
  · exact (this.2 (mem_filter.2 ⟨mem_univ _, this.1, z⟩)).elim
end Graupel.Adaptive.Keygen
