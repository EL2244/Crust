import Ml87.Glaze.JointTest.Statement.Core
/-! # Cells of `b` bits, and steering

The active signers open the sum `x` of their cells modulo `2^b`. Steering starts from `w x + T' w/2` for the width `w` of a cell. All else is the steering of
`Ml87/Glaze/JointTest/Statement/Steer`, which has cells of 11 bits alone: an offset, 64 candidates for `w₁` by moves at six places, and the pick. `Forges` and `Core`
hold for all `Rules` that choose the offset, the six places and the cost. Rules read `t` and a forger computes them, so these two bounds have content only for cheap rules. Parts (a) to (c) take those of `Statement/Rules`. -/
noncomputable section
namespace Ml87.Pingo
open Common Common.KeyOnly Finset Classical
open _root_.JointTest (Chal Fit offsetVec inside)

/-- `w = (q - 1)/2^b`, the width of a cell. -/
def width (b : ℕ) : ℕ := (q - 1) / 2 ^ b
/-- The cells of an image: `[0, q - 1)` is cut into `2^b` intervals. -/
def cells (b : ℕ) (w : Vec 8 Fq) : Pad b := fun i => ((w i).val / width b : ℕ)
/-- `W = w x + T' w/2`, the summed image that the cells of `T'` signers give. -/
def summed (b T' : ℕ) (x : Pad b) : Vec 8 Fq := fun i => (width b * (x i).val + T' * (width b / 2) : ℕ)

/-- The choices of steering. They read the public key with `t` and the opened sum. -/
structure Rules (b : ℕ) where
  /-- The number of signers whose cells are summed. -/
  signers : ℕ
  /-- The offset `(X^e, X^d, 0, …, 0)`, for `e` below 512 and `d` below 8. -/
  offset : Public → Pad b → ZMod 512 × Fin 8
  /-- The six places that may move. -/
  near : Public → Pad b → Fin 6 ↪ Fin (8 * 256)
  /-- The cost of a choice with its challenge. -/
  cost : Public → Pad b → Fin 64 → Chal → ℤ

namespace Rules
variable {b : ℕ} (R : Rules b) (k : Public) (x : Pad b)
/-- `W + A U`. -/
def point : Vec 8 Fq := summed b R.signers x + k.1.2.app (modq (offsetVec (R.offset k x)))
/-- The move of a choice at a place: toward the nearer edge where a set bit names the place, and zero elsewhere. -/
def move (j : Fin 64) (i : Fin (8 * 256)) : ℤ :=
  if ∃ n, R.near k x n = i ∧ j.val.testBit n then (if 0 ≤ lowBits (R.point k x) i then 1 else -1) else 0
/-- The candidate `w₁` of a choice. -/
def high (j : Fin 64) : High := fun i => highBits (R.point k x) i + R.move k x j i
/-- The pick, given the 64 challenges: an admissible one of least cost, or the first admissible one if the four low bits of the first cell are zero. -/
def pick (c : Fin 64 → Chal) : Option (Fin 64) :=
  let l := (List.finRange 64).filter fun j => decide (Fit (c j))
  if (x 0).val % 16 = 0 then l.head? else l.argmin fun j => R.cost k x j (c j)
end Rules

/-- **Each cell has `(q - 1)/2^b` values**, since `2¹³` divides `q - 1`. So the cells of a uniform image with no coefficient `q - 1` are uniform. -/
def CellsUniform : Prop := ∀ b ≤ 13, width b * 2 ^ b = q - 1 ∧
  (∀ c : ZMod (2 ^ b), #{a : Fq | a ≠ -1 ∧ ((a.val / width b : ℕ) : ZMod (2 ^ b)) = c} = width b) ∧ inside.map (cells b) = unif (Pad b)

/-- **An interval of high bits meets at most `2^b/16 + 1` cells**: for each shift `a`, it holds at most so many of the points `w x + a`. -/
def CellsMeet : Prop := ∀ b, 4 ≤ b → b ≤ 13 → ∀ (a : Fq) (h : ZMod 16),
  #{x : ZMod (2 ^ b) | useHint false ((width b * x.val : ℕ) + a) = h} ≤ 2 ^ b / 16 + 1

/-- **A given string is a challenge input with chance at most `2⁻⁸⁰⁰⁰`**, for a uniform opened sum and cells of 9, 10 or 11 bits. -/
def Rare : Prop := ∀ b, 9 ≤ b → b ≤ 11 → ∀ (R : Rules b) (k : Public) (mu s : Bytes),
  (unif (Pad b)).toOuterMeasure {x | ∃ j, s = mu ++ w1Encode (R.high k x j)} ≤ 1 / 2 ^ 8000

end Ml87.Pingo
