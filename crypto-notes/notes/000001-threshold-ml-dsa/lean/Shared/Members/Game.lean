import Mathlib
import Common.Basic
noncomputable section
namespace Shared.Games.Roster
open Classical Finset Function Common

def number (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)

end Shared.Games.Roster
