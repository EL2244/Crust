import NistP.Scalar.CombData.P384AdxBase

/-!
# Schedules that the checker refuses

Wrong variants of an accepted schedule.
-/
namespace NistP.Sched
open p384_adx_base

private def ok (S : Schedule) (R : Range := range0) : Bool :=
  S.accepts params384.n R (recoding.goal 1) []

example : ok p384_adx_base = true := by decide +kernel

/-- Another register as the result. -/
example : ok { p384_adx_base with out := 90 } = false := by decide +kernel

/-- A wrong tooth in a table. -/
example : ok { p384_adx_base with
    tables := p384_adx_base.tables.modify 0 fun T => { T with top := 2 * T.top } } = false := by
  decide +kernel

/-- The signs of a table lookup in the wrong order. -/
example : ok { p384_adx_base with
    steps := p384_adx_base.steps.modify 0 fun
      | .look t p l => .look t p l.reverse
      | s => s } = false := by decide +kernel

/-- A point added to itself. -/
example : ok { p384_adx_base with steps := p384_adx_base.steps ++ [.add 0 0] } = false := by
  decide +kernel

/-- A point added to its negative. -/
example : ok { p384_adx_base with steps := p384_adx_base.steps ++ [.neg 0, .add 0 92] } = false := by
  decide +kernel

/-- The range extended by the recoding of `k = 0`, for which the last sum is the point at infinity. -/
example : ok p384_adx_base { range0 with hi := range0.hi + 1 } = false := by decide +kernel

/-- A range whose high bits are not the same throughout. -/
example : ok p384_adx_base { range0 with fix := 300 } = false := by decide +kernel

end NistP.Sched
