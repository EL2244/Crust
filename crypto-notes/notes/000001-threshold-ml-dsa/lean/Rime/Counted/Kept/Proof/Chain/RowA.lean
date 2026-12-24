import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered0 : ∀ ρ ∈ Rime.rows[0]?, Covered table ρ := by decide +kernel
theorem covered10 : ∀ ρ ∈ Rime.rows[10]?, Covered table ρ := by decide +kernel
theorem covered20 : ∀ ρ ∈ Rime.rows[20]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
