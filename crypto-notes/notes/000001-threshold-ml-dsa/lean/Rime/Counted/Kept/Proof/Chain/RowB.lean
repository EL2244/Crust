import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered1 : ∀ ρ ∈ Rime.rows[1]?, Covered table ρ := by decide +kernel
theorem covered11 : ∀ ρ ∈ Rime.rows[11]?, Covered table ρ := by decide +kernel
theorem covered21 : ∀ ρ ∈ Rime.rows[21]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
