import Mathlib
import Common.Basic
noncomputable section
namespace Shared.Games.Roster
open Classical Finset Function Common

def field (x : Bytes) (a n : ℕ) : Bytes := (x.drop a).take n

end Shared.Games.Roster
