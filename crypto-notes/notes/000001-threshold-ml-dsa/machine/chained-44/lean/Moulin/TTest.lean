import Moulin.Clock
import Moulin.Sound
import Moulin.Wiped
/-! Controls: the premise on windows can hold and can fail, and a store that keeps a secret is not wiped. -/
namespace Threshold.Moulin
open Classical
/-- One corrupt party, and both honest parties act in second processes, one window apart. -/
def W3 : Num → Com := fun _ => ⟨3, 1, 3, [0]⟩
theorem calm_apart : Calm W3 ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 5)] } := by
  intro d u
  have e : List.range (W3 d).N = [0, 1, 2] := rfl
  rw [e]
  simp only [List.filter]
  split <;> split <;> split <;> simp_all [W3] <;> omega
theorem not_calm : ¬ Calm W3 ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 4)] } := fun h => by
  have := h 0 0
  have e : List.range (W3 0).N = [0, 1, 2] := rfl
  rw [e, List.filter_eq_self.2] at this
  · exact absurd this (by decide)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp [W3]
    · exact decide_eq_true (.inr ⟨0, by decide, by decide, by simp⟩)
    · exact decide_eq_true (.inr ⟨4, by decide, by decide, by simp⟩)
theorem not_wiped : ¬ Wiped ([6], [1]) := fun h => absurd (h.2.2 (.inr (.inr rfl)) 0 (by decide) (by decide)) (by decide)
end Threshold.Moulin
