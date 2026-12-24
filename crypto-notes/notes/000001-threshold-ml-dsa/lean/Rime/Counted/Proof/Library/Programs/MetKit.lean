import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.LiftTail
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Lending.Met
open Classical Finset Common Rime.Counted.Library.Named MeasureTheory

def cut (s m : ℝ) : PMF ℤ := (gauss s m).map fun x : ℤ => if |(x : ℝ) - m| ≤ 64 * s then x else ⌊m⌋
theorem cut_near {s : ℝ} (hs : 2 ≤ s) (m : ℝ) : (∀ z ∈ (cut s m).support, |z - m| ≤ 64 * s) ∧
    ∀ S, (gauss s m).toOuterMeasure S ≤ (cut s m).toOuterMeasure S + (1 / 2 ^ 1000 : NNReal) := by
  refine ⟨fun x hx => ?_, fun S => ?_⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    split_ifs with h
    · exact h
    · have := Int.floor_le m; have := Int.lt_floor_add_one m
      rw [abs_le]; constructor <;> linarith
  · rw [cut, PMF.toOuterMeasure_map_apply]
    have sub : S ⊆ ((fun x : ℤ => if |(x : ℝ) - m| ≤ 64 * s then x else ⌊m⌋) ⁻¹' S) ∪ {x | 64 * s < |(x : ℝ) - m|} :=
      fun x hx => by
        by_cases h : |(x : ℝ) - m| ≤ 64 * s
        · left; simp only [Set.mem_preimage, if_pos h]; exact hx
        · right; exact lt_of_not_ge h
    refine ((gauss s m).toOuterMeasure.mono sub).trans ((measure_union_le (μ := (gauss s m).toOuterMeasure) _ _).trans (add_le_add le_rfl ?_))
    refine (Grid.tail_le hs m).trans ((ENNReal.ofReal_le_ofReal (Grid.exp_small.trans ?_)).trans ENNReal.ofReal_coe_nnreal.le)
    push_cast; exact le_rfl

end Rime.Counted.Library.Lending.Met
