import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered6 : ∀ ρ ∈ Rime.rows[6]?, Covered table ρ := by decide +kernel
theorem covered16 : ∀ ρ ∈ Rime.rows[16]?, Covered table ρ := by decide +kernel
theorem covered26 : ∀ ρ ∈ Rime.rows[26]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
