/-! Sums, numbers read from bytes, and rounding by multiplication. Core Lean only. -/
namespace Threshold.Num

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n
/-- The number whose n bytes, least significant first, start at place o. -/
def le (b : List Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => le b o n + b.getD (o + n) 0 * 256 ^ n

def rdMul14 (w : Nat) : Nat := (w * 275146571968 + 2 ^ 46) / 2 ^ 47 % 16384

end Threshold.Num
