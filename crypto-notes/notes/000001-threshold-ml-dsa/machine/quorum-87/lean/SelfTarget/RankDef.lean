import SelfTarget.RedDef
import SelfTarget.InjDef
/-! A law that fits: a uniform function with numbered fibres. -/
namespace Threshold.Target
open Skel Classical Quant
open Cnt (Key)
open E2E (unifT)

def room (a b : Nat) : Nat := a / b + a / b / 2 ^ 121 + 1
theorem room_pos (a b : Nat) : 0 < room a b := Nat.succ_pos _
/-- Slots for each challenge: a little more than the mean number of keys. -/
noncomputable def reps : Nat := room (MM.card Key) (MM.card Ball)
def factor : Rat := 1 + 1 / 2 ^ 120
instance : Nonempty (Fin reps) := ⟨⟨0, room_pos ..⟩⟩
end Threshold.Target
