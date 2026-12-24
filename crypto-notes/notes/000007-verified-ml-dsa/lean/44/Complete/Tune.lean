/-! The numbers in the proof of completeness. -/
namespace MlDsa.Complete

/-- A coefficient x of c t₀ sets a hint with at most the chance of a success in wt |x| trials of chance e. -/
def e : Rat := 1 / 65536
def w0 : Nat := 2079
def r₁ : Nat := 398478294627846592
def r₂ : Nat := 813455849600
def r₃ : Nat := 13169464
def drop : Nat := 2104
def ex (x : Nat) : Nat := (r₁ * x + r₂ * x ^ 2 + r₃ * x ^ 3) / 2 ^ 60 - drop
def wt (x : Nat) : Nat := w0 + ex x
/-- Over the signs of c, the mean of ex is at most alpha + beta v, with v the sum of the squares of the entries of t₀ that are met. -/
def alpha : Rat := 606525 / 2 ^ 10
def beta : Rat := 10737300 / 2 ^ 40
/-- The largest such |x|. -/
def xmax : Nat := 95231
/-- A line below the chance that the hints fit. -/
def top : Rat := 999998 / 1000000
def slope : Rat := 1 / 4376151
/-- The bound on the sum of the squares of t₀, and on that of one row. -/
def cap : Nat := 7386100000
def rowCap : Nat := 2302000000
/-- The chance that c t₀ is too large. -/
def spill : Rat := 1 / 188
/-- The chance that an attempt is accepted, under a good key. -/
def least : Rat := 49626 / 1000000
/-- Minus the logarithms of the chances that 1,024 attempts fail, that s₁ vanishes in a slot, that t₀ is large, and that a key is bad. -/
def callBits : Nat := 75
def slotBits : Nat := 80
def heavyBits : Nat := 73
def keyBits : Nat := 72
end MlDsa.Complete
