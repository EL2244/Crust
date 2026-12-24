import NistP.Small.Text.Kernel
/-! # Calls that end -/
namespace NistP.Small.Text
open Isa NistP.Edge NistP.Edge.Sym

/-- On arguments of the right sizes the call ends, so it reaches no trap. -/
def Finishes (P : Program) (u : Sum) : Prop := ∀ X m args x, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P X u.name args m fun _ _ => True

theorem finishes_ways {P T jobs} {l : List Sum} (U : Units P T jobs) (c : ∀ u ∈ l, Walks P rules (jobs.map (·.sum)) u straight) : ∀ u ∈ l, Finishes P u := by
  obtain ⟨F, t, -, hs⟩ := U.world
  intro u hu X m args x ld I pw
  obtain ⟨ws, _, w, c⟩ := c u hu
  obtain ⟨v, hv, e⟩ := List.any_eq_true.1 c
  exact (((w v hv).good t rules_ok (hs _)).follows m args x ld I pw (by simp [List.isEmpty_iff.1 e])).mono fun _ _ _ => trivial

end NistP.Small.Text
