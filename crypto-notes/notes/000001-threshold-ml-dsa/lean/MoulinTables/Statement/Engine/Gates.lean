import MoulinTables.Statement.Numbers
import MoulinCores.Statement.Engine.Counted

/-! # Frazil on the engine: what the program asks of its circuits

A batch keeps gates on bits (`MoulinCores.Run.Circuit`). This file says, on values alone, what the circuits for a place of a nonce and for a
kit must compute in three rounds. The program takes any circuits that do so, as option (3) of proofs/frazil.md allows. -/
noncomputable section
namespace MoulinTables.Run
open Common Finset Classical
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit number)

/-- The circuit for one place with `w` bits of magnitude. It reads drawn bits and the sign bit (`none`), and gives the bits `m_i ⊕ s`, each as one more form. -/
structure PlaceCircuit (w : ℕ) where
  drawn : ℕ
  gates : Circuit Unit (Option (Fin drawn))
  out : Fin w → Quad Unit (Option (Fin drawn) ⊕ gates.Gate)
/-- `x = ∑ 2^i (m_i ⊕ s) - (2^w - 1) s`. -/
def PlaceCircuit.value {w : ℕ} (c : PlaceCircuit w) (b : Option (Fin c.drawn) → Bit) : ℤ :=
  number (fun i => (c.out i).value () (c.gates.wires () b)) - (2 ^ w - 1) * (b none).val
/-- On fair bits the value has the distribution `law`. -/
def PlaceCircuit.Draws {w : ℕ} (c : PlaceCircuit w) (law : PMF ℤ) : Prop :=
  c.gates.Layered ∧ (unif (Option (Fin c.drawn) → Bit)).map c.value = law

/-- The circuits of a kit. `toss` makes the coin from drawn bits: the 15 bits of `E_lo`, each as one more form, and 123 bits whose count is `E_hi`, such as `[E_hi > i]`. `cells` reads the
top seven bits of `o` and these bits, and gives the verdict bits. -/
structure KitCircuit where
  drawn : ℕ
  toss : Circuit Unit (Fin drawn)
  low : Fin 15 → Quad Unit (Fin drawn ⊕ toss.Gate)
  above : Fin 123 → Lin Unit (Fin drawn ⊕ toss.Gate)
  cells : Circuit Unit (Fin 7 ⊕ Fin 123)
  verdict : Fin 128 → Lin Unit ((Fin 7 ⊕ Fin 123) ⊕ cells.Gate)
namespace KitCircuit
variable (c : KitCircuit) (b : Fin c.drawn → Bit)
def aboveBits (i : Fin 123) : Bit := (c.above i).value () (c.toss.wires () b)
/-- `(E_lo, E_hi)`. -/
def coin : ℕ × ℕ := (number fun i => (c.low i).value () (c.toss.wires () b), #{i | c.aboveBits b i = 1})
/-- The coin has its distribution, and a verdict bit is 1 just if `Kit.Passes` holds at the cell with these seven bits. -/
structure Ok : Prop where
  layered : c.toss.Layered ∧ c.cells.Layered
  coin : (unif (Fin c.drawn → Bit)).map c.coin = Row.three.coin
  verdict : ∀ b (β : Fin 7 → Bit) j, (c.verdict j).value () (c.cells.wires () (Sum.elim β (c.aboveBits b))) =
    if 0 ≤ ((number β : ℤ) - j.val - 5) % 128 - 123 + (c.coin b).2 then 1 else 0
end KitCircuit

/-- At most `drawn` fair bits beside the sign and `gates` gates in `depth` layers, with short forms. The numbers below are caps, not the counts of proofs/frazil.md. -/
def PlaceCircuit.Counted {w : ℕ} (c : PlaceCircuit w) (drawn gates depth : ℕ) : Prop :=
  c.drawn ≤ drawn ∧ c.gates.Within gates depth 64 64 ∧ ∀ i, (c.out i).Small 64 64
def KitCircuit.Counted (c : KitCircuit) : Prop := c.drawn ≤ 200 ∧ c.toss.Within 600 60 128 128 ∧ (∀ i, (c.low i).Small 128 128) ∧
  (∀ i, (c.above i).Small 128) ∧ c.cells.Within 300 8 128 128 ∧ ∀ j, (c.verdict j).Small 1
/-- **Counted circuits meet the premises.** -/
def CircuitsCounted : Prop := (∃ c : PlaceCircuit 4, c.Draws (Row.signed Row.three.wideMasses) ∧ c.Counted 55 70 60) ∧
  (∃ c : PlaceCircuit 5, c.Draws (Row.signed Row.three.narrowMasses) ∧ c.Counted 63 95 70) ∧ ∃ c : KitCircuit, c.Ok ∧ c.Counted

end MoulinTables.Run
