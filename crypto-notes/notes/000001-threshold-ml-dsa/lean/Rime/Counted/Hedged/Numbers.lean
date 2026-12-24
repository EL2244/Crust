import Rime.Counted.Hedged.Claim
import Rime.Counted.Numbers
/-! # Rime under EUF-CMA of the hedged signer: the numbers

The claims hold at the numbers of Rime.Counted.Numbers, with a little more for the forger at five places. -/
open Rime.Counted.Numbers
namespace Rime.Counted.Hedged.Numbers
open Rime Rime.Counted Rime.Counted.Numbers
/-- The forger takes a sixteenth more steps for a move, and more at the places 27, 30, 33 and 35. -/
def table (ρ : Row) (i n : ℕ) : ℕ := Counted.Numbers.table ρ i n + if i = 0 then
  match n with | 20 => Counted.Numbers.table ρ 0 20 / 16 | 27 => 2 ^ 14 | 30 => 20 | 33 => 40 | 35 => 3 | _ => 0 else 0
/-- The rows of Rime.Counted.Numbers, and the own steps of the forger at the same counts and prices. -/
def Rows : Prop := Counted.Numbers.Rows ∧ ∀ x y, x.ρ ∈ Rime.rows →
  ∀ r ∈ [(64, 13, 64, 107), (64, 20, 64, 113), (72, 13, 81, 115), (72, 20, 81, 121), (72, 13, 128, 154), (72, 20, 128, 161)],
    Within x r.1 → Priced y r.2.1 → most x y r.2.2.1 (table x.ρ 0) ≤ 2 ^ r.2.2.2
/-- The counted claims at these numbers, and the rows. -/
def Claims : Prop := Hedged.Claims table ∧ Rows
end Rime.Counted.Hedged.Numbers
