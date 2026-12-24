import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Answers.All
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered3 : ∀ ρ ∈ Rime.rows[3]?, Covered table ρ := by decide +kernel
theorem covered13 : ∀ ρ ∈ Rime.rows[13]?, Covered table ρ := by decide +kernel
theorem covered23 : ∀ ρ ∈ Rime.rows[23]?, Covered table ρ := by decide +kernel
end Rime.Counted.Kept
