import NistP.Scalar.ScheduleCheck

/-!
# Schedules that fail

The converse of the checker for a single `x`: the schedule is run on integers, and some step is
seen to be exceptional modulo `n`.  The theorem is in `ScheduleFailThm`.
-/
namespace NistP.Sched

def Lin.int (env : List Int) : Lin → Int
  | [] => 0
  | (c, i) :: l => c * env.getD i 0 + Lin.int env l

def Step.int (tables : List Table) (x : Nat) (env : List Int) : Step → Option Int
  | .look tab top low =>
    let T := tables.getD tab default
    if tab < tables.length ∧ low.length = T.low.length then
      let e := T.entry (index x (top.eval x) low)
      some (if top.eval x then e else -e)
    else none
  | s => some (Lin.int env s.out)

def failSteps (n : Nat) (tables : List Table) (x : Nat) : List Step → List Int → Bool
  | [], _ => false
  | s :: ss, env =>
    match s.int tables x env with
    | none => false
    | some v => forceInt v fun v =>
      (s.forbid.any fun l => Lin.int env l % n == 0) || (!s.mayVanish && v % n == 0) ||
        failSteps n tables x ss (env ++ [v])

/-- Some step is exceptional for the bits of `x`. -/
def Schedule.failsAt (S : Schedule) (n x : Nat) : Bool := failSteps n S.tables x S.steps []

end NistP.Sched
