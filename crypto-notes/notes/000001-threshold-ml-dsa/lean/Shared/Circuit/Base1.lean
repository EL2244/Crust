import Mathlib
import Common.Basic
open Common

noncomputable section
namespace Shared.Circuit
open Classical Finset
open scoped ENNReal

instance : Fact (Nat.Prime q) := ⟨by norm_num⟩

end Shared.Circuit
