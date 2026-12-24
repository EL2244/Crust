import KeyMoves.Bytes.Witness.Life

/-! # The course in the ideal world, on the chosen oracles -/
namespace KeyMoves.Bytes.Witness
open KeyMoves.Witness (rings)

theorem life_ideal : idealEnd rings (life P₀).go 4096 = some (some (some true)) := by decide +kernel

end KeyMoves.Bytes.Witness
