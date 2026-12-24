import Rime.Counted.Kept.Proof.Top
import Rime.Counted.Kept.Quantum
import Rime.Counted.Kept.Witness
import Rime.Counted.Kept.Controls
import Rime.Counted.Witness.Counts
import Rime.Counted.Hedged.Proof.Top
import Rime.Counted.Hedged.Witness
/-! # Rime with counted reductions: the top theorems -/
namespace Rime
theorem counted : Counted.Numbers.Claims := Counted.claims
theorem countedKept : Counted.Kept.Numbers.Claims := Counted.Kept.claims
theorem countedHedged : Counted.Hedged.Numbers.Claims := Counted.Hedged.claims
end Rime
