/-! The numbers in the proof of completeness. -/
namespace MlDsa.Complete

/-- A coefficient x of c t₀ sets a hint with at most the chance of a success in wt |x| trials of chance e. -/
def e : Rat := 1 / 65536
def w0 : Nat := 987
def r₁ : Nat := 142915944612051648
def r₂ : Nat := 216677613129
def r₃ : Nat := 0
def drop : Nat := 1003
def ex (x : Nat) : Nat := (r₁ * x + r₂ * x ^ 2 + r₃ * x ^ 3) / 2 ^ 60 - drop
def wt (x : Nat) : Nat := w0 + ex x
/-- Over the signs of c, the mean of ex is at most alpha + beta v, with v the sum of the squares of the entries of t₀ that are met. -/
def alpha : Rat := 236868 / 2 ^ 10
def beta : Rat := 2949822 / 2 ^ 40
/-- The largest such |x|. -/
def xmax : Nat := 200704
/-- A line below the chance that the hints fit. -/
def top : Rat := 999998 / 1000000
def slope : Rat := 1 / 3103109
/-- The bound on the sum of the squares of t₀. -/
def cap : Nat := 11046700000
/-- The chance that an attempt is accepted, under a good key. -/
def least : Rat := 81563 / 1000000
/-- Minus the logarithms of the chances that 1,024 attempts fail, that s₁ vanishes in a slot, that t₀ is large, and that a key is bad. -/
def callBits : Nat := 125
def slotBits : Nat := 106
def heavyBits : Nat := 107
def keyBits : Nat := 105
end MlDsa.Complete
