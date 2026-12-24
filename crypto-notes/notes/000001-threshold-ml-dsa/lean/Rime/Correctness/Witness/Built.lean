import Rime.Correctness.Witness.Met
/-! # Rime: an honest session has an input -/
namespace Rime.Correctness
open Finset

/-- At each allowed row some world with no corrupt party has an input that a key generation and the offers leave. -/
theorem started : ∀ ρ ∈ allowed, ∃ (W : World ρ.n) (x : Input ρ W), W.C = ∅ ∧ Started x := fun ρ h => by
  obtain ⟨W, c, -, all⟩ := met ρ h
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t) (by simpa using (allowed_sizes ρ h).1.2.1)
  obtain ⟨x, -, s, -⟩ := all ⟨S, hS⟩ false
  exact ⟨W, x, c, s⟩
/-- Such an input exists at the first listed row, 2 of 2. -/
theorem built : ∃ (W : World rows[0].n) (x : Input rows[0] W), W.C = ∅ ∧ Started x :=
  started _ (allowed_of_listed (List.getElem_mem _))

end Rime.Correctness
