import Common.Smoothing.Good.W9182x1193
import Common.Smoothing.Good.W9716x1050
import Moulin.Proof.Chain.GateApart
open Common Common.Smoothing
noncomputable section
namespace Moulin.Proof.Test
open Classical Finset Shared.Games
open Shared.Gauss.Numbers (chance)
open scoped ENNReal

theorem chance_or {α : Type} (p : PMF α) (E E' : α → Prop) : chance p (fun x => E x ∨ E' x) ≤ chance p E + chance p E' :=
  MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {x | E x} {x | E' x}

theorem chance_of_ratio {α : Type} (i i' : Fintype α) [Nonempty α] {E : α → Prop} (d : DecidablePred E) {c : ℝ}
    (h : (#(@filter α E d (@univ α i')) : ℝ) / @Fintype.card α i' ≤ c) : chance (@unif α i _) E ≤ .ofReal c := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  rw [chance_unif, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card α),
    ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ h)
  congr

theorem smooth (cls : Class) : chance (unif Common.Mat)
    (fun A => ¬ Good ((Chain.floors cls).1 ^ 2) ((Chain.floors cls).2 ^ 2) A) ≤ .ofReal (1 / 2 ^ 200) := by
  cases cls
  · exact chance_of_ratio _ _ _ good_9182_1193
  · exact chance_of_ratio _ _ _ good_9716_1050

theorem matrices : Chain.Matrices := by
  have cover (A : Common.Mat) (h : ∃ cls, ¬ Chain.Good cls A) :
      (¬ Good ((Chain.floors .c32).1 ^ 2) ((Chain.floors .c32).2 ^ 2) A ∨
        ¬ Good ((Chain.floors .c128).1 ^ 2) ((Chain.floors .c128).2 ^ 2) A) ∨ ¬ Chain.Apart A := by
    obtain ⟨cls, h⟩ := h
    rcases not_and_or.1 h with h | h
    · cases cls
      · exact .inl (.inl h)
      · exact .inl (.inr h)
    · exact .inr h
  refine (chance_mono _ cover).trans ((chance_or _ _ _).trans ?_)
  refine (add_le_add ((chance_or _ _ _).trans (add_le_add (smooth .c32) (smooth .c128))) apart).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_div, one_add_one_eq_two, Chain.eMatrix]

end Moulin.Proof.Test
