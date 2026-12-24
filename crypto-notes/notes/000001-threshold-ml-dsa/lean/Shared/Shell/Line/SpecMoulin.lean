import Mathlib
import Common.Basic
open Common
noncomputable section
namespace Shared.GamesMoulin.Shared
open Classical Finset Function
instance : Fact q.Prime := ⟨by norm_num [q]⟩
end Shared.GamesMoulin.Shared
