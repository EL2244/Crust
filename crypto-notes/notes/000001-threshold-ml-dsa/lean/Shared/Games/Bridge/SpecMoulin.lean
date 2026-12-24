import Mathlib
import Common.Basic
open Common
noncomputable section
namespace Shared.GamesMoulin.Groups
open Classical Finset Function

def le (n k : ℕ) : Bytes := List.ofFn fun i : Fin n => Fin.ofNat 256 (k / 256 ^ i.val)

end Shared.GamesMoulin.Groups
