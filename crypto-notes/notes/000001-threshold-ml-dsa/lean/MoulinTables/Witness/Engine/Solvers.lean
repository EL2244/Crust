import MoulinTables.Statement.Engine.Solvers
import MoulinTables.Witness.Engine.Opened

/-! # The sizes of the set-up are met -/
noncomputable section
namespace MoulinTables.Opened.Witness
open Finset Common SeedEngine SeedEngine.Setting SeedEngine.Setup.Witness

/-- **The builds of `Witness/Engine/Opened` have the sizes of the figure on the set-up,** on the toy KEM and from the dealer, among up to 32 holders with one run each, at `2^64` calls of the hash for pair keys
or deals and `2^128` calls of the other hashes. No party holds more keys than there are names of sets. Both set-ups are toys. -/
theorem setup_sized (G : Setting) [G.Chosen] [Nonempty G.H] (n : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail) (few : Fintype.card G.H ≤ 32) (kem : Bool) :
    let V := build G n join kem
    Fintype.card V.P.K = 2 ^ 256 ∧ Fintype.card V.P.Dg = 2 ^ 512 ∧ Fintype.card V.P.Id ≤ 2 ^ 64 ∧ Fintype.card V.P.H ≤ 32 ∧
      V.O.Sized (2 ^ 64) (2 ^ 128) ∧ V.Holds (Fintype.card V.P.S) := by
  have e : Fintype.card (Fin 64 → Fin 256) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  refine ⟨?_, ?_, few.trans (by norm_num), few, ?_, fun _ _ => card_le_univ _⟩
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · cases kem
    · exact ⟨e, le_rfl, le_rfl⟩
    · exact ⟨e, toy_failure.trans_le (by positivity), by norm_num, le_rfl⟩

end MoulinTables.Opened.Witness
