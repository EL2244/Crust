/-!
# Signed digits for sums of public multiples (executable definitions)

Recodings for variable-time multi-scalar multiplication. Lists of digits begin with the least
significant one. This file imports Lean core only; the theorems are in `Digits.lean`.
-/
namespace NistP.Vartime

/-- The value of digits in radix `2^w`. -/
def evalDigits (w : Nat) : List Int → Int
  | [] => 0
  | d :: ds => d + 2 ^ w * evalDigits w ds

/-- The lowest `len` ordinary digits of `z` in radix `2^w`. -/
def radixDigits (w : Nat) : (len : Nat) → (z : Nat) → List Nat
  | 0, _ => []
  | len + 1, z => z % 2 ^ w :: radixDigits w len (z / 2 ^ w)

/-- The width-`w` non-adjacent form in radix 2, `len` digits. -/
def wnaf (w : Nat) : (len : Nat) → (k : Int) → List Int
  | 0, _ => []
  | len + 1, k =>
    let d := if k % 2 = 0 then 0 else k.bmod (2 ^ w)
    d :: wnaf w len ((k - d) / 2)

/-- Signs `e_j = ±1`, `j < len`, with `Σ e_j 2^j = k` for odd `k` below `2^len` in size: the bits
of `(k + 2^len - 1) / 2`, with `-1` for `0`. -/
def allSigns (len : Nat) (k : Int) : List Int :=
  (radixDigits 1 len ((k + 2 ^ len - 1) / 2).toNat).map fun (b : Nat) => 2 * (b : Int) - 1

/-! ### Booth windows

For a number `k` and a place `p` let `x = ⌊2 k / 2^p⌋`: bit 0 of `x` is bit `p - 1` of `k`. -/

/-- What is left to write at place `p`: `⌊k / 2^p⌋` plus the bit below. -/
def boothRest (x : Nat) : Nat := x / 2 + x % 2

/-- The digit of a window of `a ≥ 1` bit positions: the bits `p - 1, p, …, p + a - 1` of `k` with the
weights `1, 1, 2, …, 2^(a-2), -2^(a-1)`. -/
def windowDigit (a : Nat) (x : Nat) : Int :=
  (x % 2 + x / 2 % 2 ^ a : Nat) - 2 ^ a * (x / 2 ^ a % 2 : Nat)

/-- The digits for windows of any given widths, as pairs (width, digit). -/
def boothWindows : (widths : List Nat) → (x : Nat) → List (Nat × Int)
  | [], _ => []
  | a :: as, x => (a, windowDigit a x) :: boothWindows as (x / 2 ^ a)

/-- The value of digits given with the distance to the next one. -/
def evalWindows : List (Nat × Int) → Int
  | [] => 0
  | (a, d) :: r => d + 2 ^ a * evalWindows r

/-- Sliding Booth windows for one number: where the bits `p` and `p - 1` agree there is no
digit; where they differ a window of `a` bit positions gives an odd digit. -/
def slidingWidths (a x : Nat) : List Nat :=
  if x = 0 ∨ a = 0 then [] else
  if x % 2 = x / 2 % 2 then 1 :: slidingWidths a (x / 2) else a :: slidingWidths a (x / 2 ^ a)
termination_by x
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

/-- The width of the next window that two numbers share: one bit position where neither has a digit;
else three bit positions, but two where a digit of three bit positions would be `±4`. -/
def jointWidth (x y : Nat) : Nat :=
  if x % 2 = x / 2 % 2 ∧ y % 2 = y / 2 % 2 then 1
  else if (windowDigit 3 x).natAbs = 4 ∨ (windowDigit 3 y).natAbs = 4 then 2 else 3

theorem jointWidth_pos (x y : Nat) : 1 ≤ jointWidth x y := by
  unfold jointWidth; split; · omega
  split <;> omega

/-- Joint digits of two numbers `u`, `v` (given as `x = 2 u`, `y = 2 v`): triples
(width, `i`, `j`), where `(i, j)` is `(0, 0)` or names one of 40 points `i A + j R`. -/
def jointDigits (x y : Nat) : List (Nat × Int × Int) :=
  if x = 0 ∧ y = 0 then [] else
  (jointWidth x y, windowDigit (jointWidth x y) x, windowDigit (jointWidth x y) y) ::
    jointDigits (x / 2 ^ jointWidth x y) (y / 2 ^ jointWidth x y)
termination_by x + y
decreasing_by
  have h := Nat.one_lt_two_pow (Nat.ne_of_gt (jointWidth_pos x y))
  have (z : Nat) : z / 2 ^ jointWidth x y ≤ z ∧ (z ≠ 0 → z / 2 ^ jointWidth x y < z) :=
    ⟨Nat.div_le_self .., fun e => Nat.div_lt_self (by omega) h⟩
  have := this x; have := ‹∀ z, _› y; omega

example : wnaf 3 8 119 = [-1, 0, 0, -1, 0, 0, 0, 1] := by decide
example : allSigns 4 (-3) = [-1, 1, 1, -1] := by decide
example : jointDigits (2 * 53) (2 * 102) = [(3, -3, -2), (3, -1, -3), (3, 1, 2)] := by
  decide +kernel

end NistP.Vartime
