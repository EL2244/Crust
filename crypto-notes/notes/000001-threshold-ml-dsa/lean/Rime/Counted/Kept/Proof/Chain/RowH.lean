import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered7 : ∀ ρ ∈ Rime.rows[7]?, Covered table ρ := by decide +kernel
theorem covered17 : ∀ ρ ∈ Rime.rows[17]?, Covered table ρ := by decide +kernel
theorem covered27 : ∀ ρ ∈ Rime.rows[27]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
