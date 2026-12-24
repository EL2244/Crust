import NistP.Formulas.Levels.Lanes
import NistP.Scalar.CombWf
import NistP.Spec.Curve

/-!
# Idle lanes (definitions)

Sums over a common denominator all fail if one of them does, also one whose result is not used.  A schedule lists the
additions whose results are used.  `Harmless` names the lanes, used or idle, that cannot fail where the schedule is safe;
the theorems are in `IdleThm`.
-/
namespace NistP.Sched

/-- The pairs of points that a step adds by chords, as combinations of registers.  The last chord of a step that may
give the point at infinity is left out. -/
def Step.chords : Step → List (Lin × Lin)
  | .add a b false | .sub a b false => [([(1, a)], [(1, b)])]
  | .dblAdd r t false z => ([(1, r)], [(1, t)]) :: if z then [] else [([(1, r), (1, t)], [(1, r)])]
  | .add3 a b c z => ([(1, a)], [(1, b)]) :: if z then [] else [([(1, a), (1, b)], [(1, c)])]
  | .col r a b z =>
    ([(1, r)], [(1, a)]) :: ([(1, r)], [(1, b)]) :: if z then [] else [([(1, r), (1, a)], [(1, r), (1, b)])]
  | _ => []

/-- The pairs `(R, T)` of which a step gives `2 R + T`, a finite point, with `T ≠ R`. -/
def Step.parabolas : Step → List (Lin × Lin)
  | .dblAdd r t _ false => [([(1, r)], [(1, t)])]
  | s@(.lin [(_, r), (_, t)] _) => if s = .quadAdd r t then [([(2, r)], [(1, t)])] else []
  | _ => []

/-- The schedule with further steps after its own, such as additions whose results nothing uses. -/
def Schedule.pad (S : Schedule) (ds : List Step) : Schedule := { S with steps := S.steps ++ ds }

variable {G : Type*} [AddCommGroup G]

/-- The point that a combination of registers stands for when the schedule has run. -/
def Schedule.point (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) (l : Lin) : G := l.eval (run T x [] S.steps)

/-- The pairs of points that the schedule adds by chords, in either order and with either sign. -/
inductive Listed (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) : G → G → Prop
  | chord {s c} : s ∈ S.steps → c ∈ s.chords → Listed S T x (S.point T x c.1) (S.point T x c.2)
  | swap {P Q} : Listed S T x P Q → Listed S T x Q P
  | neg {P Q} : Listed S T x P Q → Listed S T x P (-Q)

/-- The lane is known not to be exceptional, or it adds a listed pair (for the first time or again), makes a step
`2 R + T` of the schedule or its negative, or doubles a point. -/
def Harmless {R : Type*} [Zero R] (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) (ps : List G) (l : Lane R) : Prop :=
  l.Ok ps ∨
    match l with
    | .add i j | .conj i j => Listed S T x (ps.getD i 0) (ps.getD j 0)
    | .twice i j => ∃ s ∈ S.steps, ∃ c ∈ s.parabolas, ∃ neg : Bool,
        ps.getD i 0 = sgn neg • S.point T x c.1 ∧ ps.getD j 0 = sgn neg • S.point T x c.2
    | .dbl _ => True
    | _ => False

/-- The points that the schedule looks up, in the order of its steps. -/
def Schedule.lookedUp (S : Schedule) (T : ℕ → ℕ → G) (x : ℕ) : List G :=
  S.steps.filterMap fun s => match s with
    | .look .. => some (s.eval T x [])
    | _ => none

/-- The schedule runs in levels with the lanes `used`, whatever harmless lanes stand idle beside them: where it is safe, and
from the points that it looks up and any spare points over a nonzero denominator, the last denominator is nonzero, and
the last pair of numbers in use stands for the schedule's result. -/
def InLevels (C : Curve) (S : Schedule) (used : List (List (Lane C.F))) : Prop :=
  ∀ (T : ℕ → ℕ → C.Point) (x : ℕ), S.Safe T x →
    ∀ (spare : List C.Point) (s : Frame C.F), s.den ≠ 0 → s.Holds (S.lookedUp T x, spare) →
    ∀ net : List (Level C.F), net.map (·.used) = used →
      EveryIdle (fun ps l => l.Reads ps ∧ Harmless S T x ps l) (S.lookedUp T x, spare) net →
      (runLevels (-3) s net).den ≠ 0 ∧
        ∃ c ∈ (runLevels (-3) s net).used.getLast?, CoOver (runLevels (-3) s net).den (S.result T x) c

/-- For a well-formed schedule: every register is read by a later step or is the result, so no step is idle.  (Sets of
numbers are written as bits.) -/
def Schedule.tight (S : Schedule) : Bool :=
  (S.steps.flatMap (·.out)).foldl (fun m t => m ||| 2 ^ t.2) (2 ^ S.out) == 2 ^ S.steps.length - 1

end NistP.Sched
