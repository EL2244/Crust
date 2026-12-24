import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered9 : ∀ ρ ∈ Rime.rows[9]?, Covered table ρ := by decide +kernel
theorem covered19 : ∀ ρ ∈ Rime.rows[19]?, Covered table ρ := by decide +kernel
theorem covered29 : ∀ ρ ∈ Rime.rows[29]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
