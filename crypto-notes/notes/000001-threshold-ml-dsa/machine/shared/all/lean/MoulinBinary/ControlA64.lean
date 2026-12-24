import MoulinBinary.ControlKit
/-! AArch64. code mid loads the secret into x9, runs mid, clears x0 to x7, x9 and x10 (but those in keep) and the top of the stack, compares and returns. -/
namespace Threshold.Processor.Control.A
open Lang

def bytes (l : List Nat) : Bytes := l.flatMap fun w => (word w).take 4
def clear (keep : List Nat) : List Nat := ((List.range 11).filter (· ∉ 8 :: keep)).map (0xD2800000 + ·)
def code (mid : List Nat) (keep : List Nat := []) : Bytes := bytes (0x39400089 :: mid ++ clear keep ++ [0xF81F0FE0, 0xF84107E0, 0xF100001F, 0xD65F03C0])
/-- A jump over an instruction; a jump to the next one; an index of a read and of a write; an amount of a shift; a divisor; the upper half
of a factor; a push. -/
def timed : List Bytes := [[0xF100013F, 0x54000040, 0xD280000A], [0xF100013F, 0x54000020], [0x3869682A], [0xD280000A, 0x3829682A], [0x9AC9214A],
  [0x91000529, 0x9AC9094A], [0xD3607D29, 0x9B0A7D29], [0xF81F0FE9, 0xF84107E9]].map (code ·)
/-- The secret stays in x9, in v0, in the workspace, in the flags, or on the stack, where an earlier call has left it. -/
def left : List Bytes := [code [] [9], code [0x4E080D20], code [0x39000029],
  bytes (0x39400089 :: clear [9] ++ [0xF81F0FE0, 0xF84107E0, 0xF100013F, 0xD2800009, 0xD65F03C0]), bytes (clear [] ++ [0xF100001F, 0xD65F03C0])]
theorem timed_differ : ∀ b ∈ timed, Times Machine.a64 b 0 := fun b h =>
  times a64_eq ((by decide +kernel : ∀ b ∈ timed, trial Machine.a64 b 0 a64 = some (true, false)) b h)
theorem left_differ : ∀ b ∈ left, Leaves Machine.a64 b 0 := fun b h =>
  leaves a64_eq ((by decide +kernel : ∀ b ∈ left, trial Machine.a64 b 0 a64 = some (false, false)) b h)
/-- Without a flaw: no operation, a conditional select. -/
theorem clean0 : Passes Machine.a64 (code []) 0 := passes a64_eq (by decide +kernel)
theorem clean1 : Passes Machine.a64 (code [0xF100013F, 0x9A8A0129]) 0 := passes a64_eq (by decide +kernel)

end Threshold.Processor.Control.A
