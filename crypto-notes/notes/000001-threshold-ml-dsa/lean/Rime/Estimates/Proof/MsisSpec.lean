import Mathlib
noncomputable section
namespace Rime.Estimates.Sess
open Classical Finset Function
variable {Q Z : Type}
abbrev every {Q' : Type} (o' : Q' → Bool) : Q' ⊕ Z → Bool := Sum.elim o' fun _ => true
end Rime.Estimates.Sess
