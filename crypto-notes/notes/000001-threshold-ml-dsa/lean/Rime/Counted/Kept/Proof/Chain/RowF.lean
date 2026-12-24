import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered5 : ∀ ρ ∈ Rime.rows[5]?, Covered table ρ := by decide +kernel
theorem covered15 : ∀ ρ ∈ Rime.rows[15]?, Covered table ρ := by decide +kernel
theorem covered25 : ∀ ρ ∈ Rime.rows[25]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
