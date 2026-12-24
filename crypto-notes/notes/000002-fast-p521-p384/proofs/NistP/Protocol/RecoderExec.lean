import NistP.Protocol.DigitsExec
import NistP.Protocol.StepsExec

/-!
# A recoder for sums of public multiples (executable definition)

Sliding Booth windows of each scalar, merged by position; they are the digits of the width-`w` NAF
(Okeya, Schmidt-Samoa, Spahn and Takagi, ePrint 2004/195). This file needs no library beyond Lean's core; the
theorem is in `Recoder.lean`.
-/
namespace NistP.Vartime

/-- The steps of sliding windows of `w` bit positions from position `p` on; `x` is twice the scalar's size,
shifted down by `p` bit positions, and `neg` its sign. -/
def boothSteps (w table : Nat) (neg : Bool) (p x : Nat) : List PosStep :=
  if x = 0 ∨ w = 0 then [] else
  if x % 2 = x / 2 % 2 then boothSteps w table neg (p + 1) (x / 2) else
  let d := windowDigit w x
  ⟨p, table, d.natAbs / 2, decide (d < 0) != neg⟩ :: boothSteps w table neg (p + w) (x / 2 ^ w)
termination_by x
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

/-- The steps for the scalars `ks` with the window widths `ws`. -/
def recode (ws : List Nat) (ks : List Int) : List PosStep :=
  ((List.range ks.length).flatMap fun t =>
    boothSteps (ws.getD t 0) t (ks.getD t 0 < 0) 0 (2 * (ks.getD t 0).natAbs)).mergeSort
    fun a b => a.pos ≤ b.pos

#guard recode [3, 4] [119, -6] == [⟨0, 0, 0, true⟩, ⟨1, 1, 1, true⟩, ⟨3, 0, 0, true⟩, ⟨7, 0, 0, false⟩]

end NistP.Vartime
