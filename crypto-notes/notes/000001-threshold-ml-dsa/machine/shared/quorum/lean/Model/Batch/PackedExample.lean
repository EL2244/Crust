import Model.Batch.PackedCoins
import Model.Fields
set_option exponentiation.threshold 400
set_option linter.unusedSectionVars false
namespace MM.Packed.Example
open Lean.Grind MM MM.Packed Sys Fields

/-- The points of the folds: 972 pieces. -/
def trueFold (M2 : Nat) : Fold EP :=
  ⟨972, M2, fun i => XP.emb (zetaL ^ if i < 972 then 2 * i else 2 * (i - 972) + 1), fun i => XP.emb (nat i)⟩

theorem trueFold_ok {M2 : Nat} (h1 : 1 ≤ M2) (h2 : 2 * M2 < Fields.P) : (trueFold M2).Ok := by
  refine ⟨by simp only [trueFold]; omega, h1, XP.hom.distinct (Distinct.of_inj List.nodup_range fun a ha b hb e => ?_),
    XP.hom.distinct (distinct_nat List.nodup_range fun i hi => by have := List.mem_range.1 hi; simp only [trueFold] at this; omega)⟩
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  simp only [trueFold] at ha hb
  have := zetaL_pow_inj _ _ (by split <;> omega) (by split <;> omega) e
  split at this <;> split at this <;> omega

end MM.Packed.Example
