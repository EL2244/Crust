import Aggregate.Outer.Statement.Rounds

open scoped ENNReal

namespace Aggregate.Circuit.Rounds

namespace Prot

variable {S T : Type}

theorem Doomed.mono_real {κ κ' : ℝ} {R : S → Prop} {p : Prot S} (hκ : κ ≤ κ')
    (h : Doomed (ENNReal.ofReal κ) R p) : Doomed (ENNReal.ofReal κ') R p :=
  h.mono (ENNReal.ofReal_le_ofReal hκ) fun _ h => h

end Prot

end Aggregate.Circuit.Rounds
