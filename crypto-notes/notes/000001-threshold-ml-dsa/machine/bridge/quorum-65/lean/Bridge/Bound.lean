import Moulin.Stmt
open Threshold.Moulin E2E
/-- The cap on queries in Secure. -/
abbrev Bridge.cap : Nat := 2 ^ 252
/-- The bound of Secure, for q queries in all. -/
noncomputable def Bridge.bound (B : Red) (γ : Rat) (q n k r g : Nat) : Rat :=
  21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds q n) + advKem k r B.kem + delta γ q n (k * r))
