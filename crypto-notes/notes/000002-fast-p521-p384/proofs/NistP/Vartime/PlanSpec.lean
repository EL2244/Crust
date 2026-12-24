import NistP.Cert.Shell.VtMath
import NistP.Protocol.RecoderExec
/-! # What the planners of steps return -/
namespace NistP.Vartime
open Isa NistP.Shell

/-- The sliding windows of the numbers in the rows `rows` of `k`, merged by position. -/
def planned (c : SlotParams) (rows : List ℕ) (k : ℕ → W) (widths signs : W) : List PosStep :=
  recode ((List.range 4).map fun t => (widthOf widths t).toNat) ((List.range 4).map (tableScalar c rows k signs))

/-- The rows that are used hold numbers below `2 ^ bits`, with two zero words behind, and have windows of 5 to 10 places; the
others have the width 1. -/
def Suits (c : SlotParams) (rows : List ℕ) (k : ℕ → W) (widths : W) : Prop := ∀ t < 4,
  if t ∈ rows then wordsValue k (c.W + 2) (t * c.stride) < 2 ^ c.bits ∧ 5 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 10
  else widthOf widths t = 1

/-- Arguments: room for 256 steps, four rows, the widths and the signs. Results: the steps and their number. The number is 0, or the
steps pass the check; and if the numbers suit and there are at most `most` windows, these windows are returned. -/
def PlanFullRel (c : SlotParams) (rows : List ℕ) (x y : List W) : Prop :=
  let k := word (sub x 256 (4 * c.stride))
  let widths := word x (256 + 4 * c.stride)
  let signs := word x (257 + 4 * c.stride)
  let l := planned c rows k widths signs
  (word y 256 = 0 ∨ slotCheck c rows (sub y 0 c.most) (word y 256) k widths signs = true) ∧
  (Suits c rows k widths → l.length ≤ c.most → (word y 256).toNat = l.length ∧ stepsOf (sub y 0 c.most) (word y 256) = l)

end NistP.Vartime
