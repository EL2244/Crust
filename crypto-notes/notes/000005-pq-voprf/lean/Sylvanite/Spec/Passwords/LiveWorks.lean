import Sylvanite.Spec.Passwords.Works
import Sylvanite.Spec.Passwords.Limit
import Sylvanite.Spec.Passwords.Allowance
/-!
What the stories with the client's ledger and the server's quota table need at the start: `Spare`, that every name has
`n` units at a time, and `Start`. Caches stay empty, the table has room for new names, steps run in turn, and nobody
else uses the ledger or the table.
-/
namespace Sylvanite.Pw
open Final Login Limit

/-- Every name, used or not, has `n` units at the time `now`. -/
def Spare (rates : Rate × Rate) (q : Quota) (n now : ℕ) : Prop := ∀ k, ∃ x, charge rates (q k) n now = .ok x

variable (shape : Bytes → Option Shape) (r : Rate) (rates : Rate × Rate)

/-- What the stories need at the start: neither clock runs backwards, both stay in their windows up to call `n`,
the ledger has a unit, and every name has `u` units, at least the cost of the whole story. -/
structure Start (t : ℕ → ℕ × ℕ) (n : ℕ) (L : Ledger) (q : Quota) (u : ℕ) : Prop where
  mono : Monotone t
  server : Window rates (t 0).1 (t n).1
  client : Window (r, r) (t 0).2 (t n).2
  unit : ∃ L', reserve r (t 0).2 L 0 = .ok L'
  spare : Spare rates q u (t 0).1

end Sylvanite.Pw
