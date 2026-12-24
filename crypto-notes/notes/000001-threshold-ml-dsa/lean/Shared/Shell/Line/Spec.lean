import Mathlib
import Common.Basic
open Common
noncomputable section
namespace Shared.Games.Shared
open Classical Finset Function
instance : Fact q.Prime := ⟨by norm_num [q]⟩
end Shared.Games.Shared
