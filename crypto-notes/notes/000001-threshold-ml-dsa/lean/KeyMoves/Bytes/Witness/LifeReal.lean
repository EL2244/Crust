import KeyMoves.Bytes.Witness.Life

/-! # The course in the real world, on the chosen oracles -/
namespace KeyMoves.Bytes.Witness
open KeyMoves.Witness (rings)

theorem life_real : ∃ r ∈ realEnd rings (life P₀).go 4096, r.1 = some (some true) ∧ ∃ G ∈ r.2.1.gens ⟨0, false⟩, Standing F₀ P₀ r.2.1 ⟨0, false⟩ G ∧
    r.2.1.past.triggers.length = 3 := by decide +kernel

end KeyMoves.Bytes.Witness
