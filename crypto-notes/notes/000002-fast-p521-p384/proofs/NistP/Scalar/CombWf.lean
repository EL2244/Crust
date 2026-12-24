import NistP.Scalar.Comb
import NistP.Scalar.ScheduleFail

/-!
# Side conditions on schedules and recodings

Cheap tests that make the statements about a schedule say what they seem to say.
This file imports no more than Lean's core library; the theorems are in `CombSpec`.
-/
namespace NistP.Sched

/-- The step has a flag that allows its result to be the point at infinity. -/
def Step.last : Step → Bool
  | .add _ _ z | .sub _ _ z | .dblAdd _ _ _ z | .add3 _ _ _ z | .col _ _ _ z => z
  | _ => false

/-- `4 R + T` by one formula that is right unless `2 R = O`, `T = O`, `2 R = T` or `4 R + T = O`. -/
def Step.quadAdd (r t : Nat) : Step :=
  .lin [(4, r), (1, t)] [[(2, r)], [(1, t)], [(2, r), (-1, t)], [(4, r), (1, t)]]

/-- A general combination other than `quadAdd`. -/
def Step.isLin : Step → Bool
  | s@(.lin [(_, r), (_, t)] _) => s != .quadAdd r t
  | .lin .. => true
  | _ => false

/-- Every step is a named operation on registers defined before it, the result register exists,
and only the step that defines it may give the point at infinity by its flag. -/
def Schedule.wf (S : Schedule) : Bool :=
  S.out < S.steps.length && S.steps.zipIdx.all fun (s, i) =>
    !s.isLin && (s.out.all fun t => t.2 < i) && (!s.last || i == S.out)

/-- The odd representative has at most `L` bits. -/
def Recoding.fits (n : Nat) : Recoding → Bool
  | .odd L | .triple L _ => n < 2 ^ L
  | .high L | .avoid L _ => 2 * n ≤ 2 ^ L
  | .offset _ | .shift .. => true

/-- The scalars below `n` that are recoded to `x`. -/
def Recoding.scalars (r : Recoding) (n x : Nat) : List Nat :=
  let v := (r.goal 1).eval x
  [(v % n).toNat, (-v % n).toNat].filter fun k => r.x n k == x

/-- The same steps without the excluded relations. -/
def Step.relax : Step → Step
  | .look t a b => .look t a b
  | s => .lin s.out []

def Schedule.relax (S : Schedule) : Schedule := { S with steps := S.steps.map Step.relax }

/-- The side conditions, and: `K` holds all scalars that are recoded to a member of `E`, and every
scalar of `K` does meet an exceptional step. -/
def sideOk (S : Schedule) (n : Nat) (r : Recoding) (D : Int) (E K : List Nat) : Bool :=
  S.wf && r.fits n && D % n != 0 && (E.all fun x => (r.scalars n x).all K.contains) &&
    K.all fun k => Nat.blt 0 k && Nat.blt k n && S.failsAt n (r.x n k)

end NistP.Sched
