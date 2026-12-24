import MoulinTables.Statement.Engine.Gates

/-! # Frazil on the engine in two rounds: what the program asks of its circuits

A place of a nonce takes the circuits of `Engine/Gates`, with the masses of its row. This file gives the sizes of a row in bits, and says what the
circuits of a kit must compute on a circle of `G` cells. The program takes any circuits that do so, as option (3) of proofs/frazil.md allows. -/
noncomputable section
namespace MoulinTables
open Common Finset Classical
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit number)

namespace Row
/-- The bits of `E_lo`, and the bits of a cell above them, so that `G = 2^cellBits`. -/
def lowBits : Row → ℕ | three => 15 | two => 18 | _ => 17
@[inherit_doc lowBits] def cellBits : Row → ℕ | three => 7 | two => 4 | _ => 5
theorem low_add_cell (r : Row) : r.lowBits + r.cellBits = 22 := by cases r <;> rfl
/-- The place of a bit of the cell among the 22 bits of `o`. -/
def topBit (r : Row) (b : Fin r.cellBits) : Fin 22 := ⟨r.lowBits + b.val, by have := r.low_add_cell; omega⟩
/-- The parts of a nonce lie modulo `2^(wideTop + 1) = 2^n` and `2^(narrowTop + 1) = 2^(n - 1)`. -/
def wideTop : Row → Fin 22 | three | twoSmall => 16 | _ => 17
@[inherit_doc wideTop] def narrowTop : Row → Fin 22 | three | twoSmall => 15 | _ => 16
end Row

namespace Two.Run
open MoulinTables.Run (PlaceCircuit)
/-- The circuits of a kit. `toss` makes the coin from drawn bits: the bits of `E_lo`, each as one more form, and `G - 1 - k₀` bits whose count is `E_hi`, such
as `[E_hi > i]`. `cells` reads the top bits of `o` and these bits, and gives the verdict bits. -/
structure KitCircuit (r : Row) where
  drawn : ℕ
  toss : Circuit Unit (Fin drawn)
  low : Fin r.lowBits → Quad Unit (Fin drawn ⊕ toss.Gate)
  above : Fin r.top → Lin Unit (Fin drawn ⊕ toss.Gate)
  cells : Circuit Unit (Fin r.cellBits ⊕ Fin r.top)
  verdict : Fin r.cells → Lin Unit ((Fin r.cellBits ⊕ Fin r.top) ⊕ cells.Gate)
namespace KitCircuit
variable {r : Row} (c : KitCircuit r) (b : Fin c.drawn → Bit)
def aboveBits (i : Fin r.top) : Bit := (c.above i).value () (c.toss.wires () b)
/-- `(E_lo, E_hi)`. -/
def coin : ℕ × ℕ := (number fun i => (c.low i).value () (c.toss.wires () b), #{i | c.aboveBits b i = 1})
/-- The coin has its distribution, and a verdict bit is 1 just if `Attempt.Passes` holds at the cell with these top bits. -/
structure Ok : Prop where
  layered : c.toss.Layered ∧ c.cells.Layered
  coin : (unif (Fin c.drawn → Bit)).map c.coin = r.coin
  verdict : ∀ b (β : Fin r.cellBits → Bit) j, (c.verdict j).value () (c.cells.wires () (Sum.elim β (c.aboveBits b))) =
    if 0 ≤ ((number β : ℤ) - j.val - r.k₀ - 1) % r.cells + r.k₀ - r.cells + 1 + (c.coin b).2 then 1 else 0
/-- Caps on fair bits, gates, layers and forms. They are not the counts of proofs/frazil.md. -/
def Counted : Prop := c.drawn ≤ 200 ∧ c.toss.Within 400 60 64 64 ∧ (∀ i, (c.low i).Small 64 64) ∧
  (∀ i, (c.above i).Small 64) ∧ c.cells.Within 64 8 64 64 ∧ ∀ j, (c.verdict j).Small 1
end KitCircuit

/-- **Counted circuits meet the premises,** on each row in two rounds. -/
def CircuitsCounted : Prop := ∀ r : Row, r ≠ .three → (∃ c : PlaceCircuit 4, c.Draws (Row.signed r.wideMasses) ∧ c.Counted 55 70 60) ∧
  (∃ c : PlaceCircuit 5, c.Draws (Row.signed r.narrowMasses) ∧ c.Counted 63 95 70) ∧ ∃ c : KitCircuit r, c.Ok ∧ c.Counted

end Two.Run
end MoulinTables
