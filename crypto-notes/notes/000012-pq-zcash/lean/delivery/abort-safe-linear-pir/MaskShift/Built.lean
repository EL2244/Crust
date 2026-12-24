import MaskShift.Interleaving
/-! A schedule in which two sessions overlap meets the hypothesis of Many.safe on schedules. -/
namespace MaskShift
theorem overlap (i : Fin 2) : Nonempty (Split [.start 0, .start 1, .shift 1, .shift 0, .fin 0, .fin 1] i) :=
  match i with
  | 0 => ⟨[], [.start 1, .shift 1], [], [.fin 1], rfl, by simp [Ev.who]⟩
  | 1 => ⟨[.start 0], [], [.shift 0, .fin 0], [], rfl, by simp [Ev.who]⟩
end MaskShift
