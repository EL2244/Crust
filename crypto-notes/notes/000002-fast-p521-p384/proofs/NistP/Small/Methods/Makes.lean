import NistP.Small.Text.Makes
/-! # Calls on given values: fastp_init_with -/
namespace NistP.Small.Text
open NistP.Edge

/-- fastp_init_with ends with this status, and the curve begins with the words l. -/
def MakesWith (P : Program) (X : Outside) (bits cpu method status : Nat) (l : List Nat) : Prop :=
  ∃ m seen, Runs P X "fastp_init_with" (initArgs P bits cpu ++ [.int method]) (fresh P) (.int status) m seen ∧ begins P m l = true

def makingWith (P : Program) (X : Taint.Far) (bits cpu method status : Nat) (l : List Nat) : Step.Job :=
  ⟨.ends X status l, "fastp_init_with", initArgs P bits cpu ++ [.int method], [.coloured (8 * curveWords) true [], .unset (8 * workWords)]⟩

theorem makesWith {P bits cpu method status l} (X : Taint.Far) (c : Step.Walks P [makingWith P X bits cpu method status l]) : MakesWith P X.outside bits cpu method status l := by
  obtain ⟨m, seen, r, h⟩ := c.runs (.head _) rfl
  refine ⟨m, seen, r, List.all_eq_true.2 fun x hx => ?_⟩
  obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  simp [h x.2 k, k, e]

end NistP.Small.Text
