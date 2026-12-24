import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered8 : ∀ ρ ∈ Rime.rows[8]?, Covered table ρ := by decide +kernel
theorem covered18 : ∀ ρ ∈ Rime.rows[18]?, Covered table ρ := by decide +kernel
theorem covered28 : ∀ ρ ∈ Rime.rows[28]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
