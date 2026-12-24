import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered2 : ∀ ρ ∈ Rime.rows[2]?, Covered table ρ := by decide +kernel
theorem covered12 : ∀ ρ ∈ Rime.rows[12]?, Covered table ρ := by decide +kernel
theorem covered22 : ∀ ρ ∈ Rime.rows[22]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
