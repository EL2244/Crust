import Model.Batch.PackedLayout2
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

namespace Layout
open Lay
variable {T : Task} {L : Layout F E ι T}

theorem cover' : 2 ^ 8 ≤ T.c * T.κ := by have := T.cover; rw [Nat.mul_comm]; omega

theorem tgt_eq (a b : Nat → E → E) (j g : Nat) : (L.P.log a b).tgt j g
    = (if T.n4 ≤ j ∧ j < T.n4 + T.b then mix 8 (L.Xe.emb L.c0) ((L.P.log a b).resUnit ((j - T.n4) / T.c))
        (T.c * g + (j - T.n4) % T.c) else 0)
      + (if nA T ≤ j ∧ j < nA T + T.b then (L.P.nc (j - nA T) g).fn b 0 else 0)
      + if nB T ≤ j ∧ j < nB T + 248 * T.G then (L.P.td (j - nB T) g).fn b 0 else 0 := by
  rw [T.b_eqc]; rfl

def jm (T : Task) (i : Nat) : Nat := 2 * T.R + i + if i < T.zr 4 then 0 else if i < T.zr 4 + 159 * T.G then T.b else 2 * T.b

end Layout
end MM.Packed
