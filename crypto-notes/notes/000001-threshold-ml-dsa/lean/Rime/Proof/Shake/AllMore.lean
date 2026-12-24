import Rime.Proof.Shake.LeastAll
import Rime.Proof.Shake.PlainAll
import Rime.Proof.Shake.Rows
import Rime.Proof.Shake.Stock
import Rime.Proof.Shake.StockRead
import Rime.Witness.Shake
open Rime.Witness.Shake
namespace Rime.Shake
theorem more : Claims ∧ Stock.Claims ∧ Stock.Reads ∧ Least.Claims ∧ Plain.Claims ∧ Rows.Claims ∧ Witness.Shake.Claims :=
  ⟨claims, Stock.claims, Stock.reads, Least.claims, Plain.claims, Rows.claims, Witness.Shake.claims⟩
end Rime.Shake
