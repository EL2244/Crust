import Rime.Estimates.Proof.StatementTop
import Rime.Estimates.Repair.All
import Rime.Estimates.Repair.Proof.Forgery.All
import Rime.Estimates.Repair.Proof.Identity.All
import Rime.Estimates.Repair.Proof.LateKeys.Top
import Rime.Main
/-! # Rime with keys from seeds, repair and estimates: the top theorem -/
namespace Rime.Estimates
theorem unforgeable : Claim :=
  ⟨numbers_of Repair.Model.Hedged.claims.2.2.2, ⟨Rime.unforgeable.2.2.1.1, Grid.widths_priced⟩,
    classical_of Repair.Model.Hedged.claims.2.1.2.1,
    quantum_of Repair.Model.Hedged.claims.2.1.2.2.1, Repair.Model.Hedged.claims.2.1.2.2.2,
    ⟨Rime.unforgeable.2.2.2.2.2.1, piece_eq, msis_eq, fun {_} => ⟨Repair.LateKeys.claims.1, Repair.Slip.claims.2.1⟩, purposes⟩,
    Repair.Model.claims.2.2.2.1, Repair.Model.claims.2.2.2.2, below Repair.Model.claims.1.2.2.2.1,
    fun {_} => ⟨Repair.Costs.asks, Repair.Closed.solverRows, Repair.Identity.all.1.2.2.2.2,
    Repair.Plain.Bytes.claims.2.2.2.2.1, Repair.Plain.claims.2.2.2.2.1, ⟨Repair.End.claims.2.2.1, Repair.End.claims.2.1⟩,
    Repair.LateKeys.claims.2⟩⟩
end Rime.Estimates
