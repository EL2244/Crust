import NistP.Scalar.Comb

/-!
# Schedules whose last addition may add a point to itself

This file imports no more than Lean's core library; the theorem is in `CombLastThm`.
-/
namespace NistP.Sched

/-- The schedule with its last step replaced by `A + B` for finite points that are not opposite
but may be equal. -/
def Schedule.weakLast (S : Schedule) (a b : Nat) : Schedule :=
  { S with steps := S.steps.dropLast ++
      [.lin [(1, a), (1, b)] [[(1, a)], [(1, b)], [(1, a), (1, b)]]] }

end NistP.Sched
