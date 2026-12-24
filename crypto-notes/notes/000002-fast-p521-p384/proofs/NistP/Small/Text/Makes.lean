import NistP.Small.Check.Text
import NistP.Small.Step.Start
/-! # Calls on given values: fastp_init -/
namespace NistP.Small.Text
open NistP.Edge

/-- fastp_init ends with 0, and the curve begins with the words l. -/
def Makes (P : Program) (X : Outside) (bits cpu : Nat) (l : List Nat) : Prop :=
  ∃ m seen, Runs P X "fastp_init" (initArgs P bits cpu) (fresh P) (.int 0) m seen ∧ begins P m l = true

def making (P : Program) (X : Taint.Far) (bits cpu : Nat) (l : List Nat) : Step.Job := ⟨.ends X 0 l, "fastp_init", initArgs P bits cpu, [.coloured (8 * curveWords) true [], .unset (8 * workWords)]⟩

theorem nothing_outside : Taint.Far.none.outside = fun _ _ _ => none := by funext; exact ite_self _
theorem makes {P bits cpu l} (X : Taint.Far) (c : Step.Walks P [making P X bits cpu l]) : Makes P X.outside bits cpu l := by
  obtain ⟨m, seen, r, h⟩ := c.runs (.head _) rfl
  refine ⟨m, seen, r, List.all_eq_true.2 fun x hx => ?_⟩
  obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  simp [h x.2 k, k, e]

end NistP.Small.Text
