import MoulinTables.Proof.Engine.Circuits.Kit
import MoulinTables.Proof.Engine.Circuits.Rows

/-! # Counted circuits meet the premises -/
namespace MoulinTables.Run
open Place Kit

theorem circuitsCounted : CircuitsCounted :=
  let ⟨w, hw, cw⟩ := Rows.wide_rows; let ⟨n, hn, cn⟩ := Rows.narrow_rows; let ⟨k, hk, d, t, l, a, c, v⟩ := exists_kit
  ⟨⟨w, hw, Counted.mono cw (by norm_num) (by norm_num) (by norm_num)⟩, ⟨n, hn, Counted.mono cn le_rfl (by norm_num) (by norm_num)⟩,
    k, hk, d.trans_le (by norm_num), ⟨t.1.trans (by norm_num), t.2.1.trans (by norm_num), t.2.2⟩,
    fun i => small_up (l i) (by norm_num) (by norm_num), fun i => (a i).trans (by norm_num),
    ⟨c.1.trans (by norm_num), c.2.1.trans (by norm_num), c.2.2⟩, v⟩
theorem circuitsExist : (∃ c : PlaceCircuit 4, c.Draws (Row.signed Row.three.wideMasses)) ∧
    (∃ c : PlaceCircuit 5, c.Draws (Row.signed Row.three.narrowMasses)) ∧ ∃ c : KitCircuit, c.Ok :=
  let ⟨⟨w, hw, _⟩, ⟨n, hn, _⟩, k, hk, _⟩ := circuitsCounted; ⟨⟨w, hw⟩, ⟨n, hn⟩, k, hk⟩

end MoulinTables.Run
