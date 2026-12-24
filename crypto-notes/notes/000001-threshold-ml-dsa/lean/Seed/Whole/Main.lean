import Seed.Whole.Proof.Unbiased
import Seed.Whole.Proof.Unique
import Seed.Whole.Witness.Sizes
import Seed.Whole.Witness.Moves
/-! # The session's bounds at 25 parties: top theorems -/
namespace Seed.Whole
open Seed.Session Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] [Fintype Dp] [Nonempty Dp] [Fintype X] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg)
  (kem : Kem Sd Cn EK DK Ct K)
theorem at_size : Session.Whole.Bounds Y w Dg X Gs Lg sig kem := Session.Whole.bounds sig kem
theorem one_value : Session.Whole.Unique Y w Dg X Gs Lg sig kem := Session.Whole.unique sig kem
theorem no_bias : Session.Whole.Unbiased Y w Dg X Gs Lg sig kem := Session.Whole.unbiased sig kem
omit sig kem in
theorem guard_withholds : Session.Whole.Withheld Y w Dg Ss X O Rn Sg Dp Gs Lg := Session.Whole.withheld
end Seed.Whole
