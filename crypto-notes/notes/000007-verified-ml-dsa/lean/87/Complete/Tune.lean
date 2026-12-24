/-! The numbers in the proof of completeness. -/
namespace MlDsa.Complete

/-- A coefficient x of c t₀ sets a hint with at most the chance of a success in wt |x| trials of chance e. -/
def e : Rat := 1 / 65536
def w0 : Nat := 993
def r₁ : Nat := 143073427398689184
def r₂ : Nat := 211489520608
def r₃ : Nat := 0
def drop : Nat := 1001
def ex (x : Nat) : Nat := (r₁ * x + r₂ * x ^ 2 + r₃ * x ^ 3) / 2 ^ 60 - drop
def wt (x : Nat) : Nat := w0 + ex x
/-- Over the signs of c, the mean of ex is at most alpha + beta v, with v the sum of the squares of the entries of t₀ that are met. -/
def alpha : Rat := 276293 / 2 ^ 10
def beta : Rat := 2844689 / 2 ^ 40
/-- The largest such |x|. -/
def xmax : Nat := 245760
/-- A line below the chance that the hints fit. -/
def top : Rat := 999998 / 1000000
def slope : Rat := 1 / 4094858
/-- The bound on the sum of the squares of t₀. -/
def cap : Nat := 14502900000
/-- The chance that an attempt is accepted, under a good key. -/
def least : Rat := 81342 / 1000000
/-- Minus the logarithms of the chances that 1,024 attempts fail, that s₁ vanishes in a slot, that t₀ is large, and that a key is bad. -/
def callBits : Nat := 125
def slotBits : Nat := 146
def heavyBits : Nat := 124
def keyBits : Nat := 123
end MlDsa.Complete
