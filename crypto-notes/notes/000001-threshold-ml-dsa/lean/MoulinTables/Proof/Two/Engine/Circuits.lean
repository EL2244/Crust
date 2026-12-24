import MoulinTables.Proof.Two.Engine.Circuits.Kit

/-! # Counted circuits meet the premises in two rounds -/
namespace MoulinTables.Two.Run
open MoulinTables.Run (PlaceCircuit)
open MoulinTables.Run.Place MoulinCores.Circuits

/-- The two parts of a nonce, from alias tables, on each row. -/
theorem places (r : Row) : (∃ c : PlaceCircuit 4, c.Draws (Row.signed r.wideMasses) ∧ c.Counted 55 70 60) ∧
    ∃ c : PlaceCircuit 5, c.Draws (Row.signed r.narrowMasses) ∧ c.Counted 63 95 70 := by
  have t : 47 ≤ r.t₁ ∧ r.t₁ ≤ 48 := by cases r <;> decide
  obtain ⟨T, hT⟩ := exists_table 15 (r.t₁ - 1) _ ((totals r).1.trans (by
    rw [show r.t₁ + 3 = 4 + (r.t₁ - 1) by omega, pow_add]; norm_num))
  obtain ⟨T', hT'⟩ := exists_table 31 58 _ ((totals r).2.1.trans (by norm_num))
  exact ⟨⟨place 4 T, draws rfl T hT, Counted.mono (counted T (by norm_num)) (by omega) (by omega) (by omega)⟩,
    place 5 T', draws rfl T' hT', Counted.mono (counted T' (by norm_num)) le_rfl (by norm_num) (by norm_num)⟩

theorem circuitsCounted : CircuitsCounted := fun r h => ⟨(places r).1, (places r).2, by
  cases r
  exacts [absurd rfl h, Kit.kit_two, Kit.kit_twoFine, Kit.kit_twoSmall]⟩
theorem circuitsExist {r : Row} (h : r ≠ .three) : (∃ c : PlaceCircuit 4, c.Draws (Row.signed r.wideMasses)) ∧
    (∃ c : PlaceCircuit 5, c.Draws (Row.signed r.narrowMasses)) ∧ ∃ c : KitCircuit r, c.Ok :=
  let ⟨⟨w, hw, _⟩, ⟨n, hn, _⟩, k, hk, _⟩ := circuitsCounted r h; ⟨⟨w, hw⟩, ⟨n, hn⟩, k, hk⟩

end MoulinTables.Two.Run
