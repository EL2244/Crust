import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered4 : ∀ ρ ∈ Rime.rows[4]?, Covered table ρ := by decide +kernel
theorem covered14 : ∀ ρ ∈ Rime.rows[14]?, Covered table ρ := by decide +kernel
theorem covered24 : ∀ ρ ∈ Rime.rows[24]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
