import Refine.LargeEngine.Statement.Program
/-! # Sources, covers and masks read words of their own

In a plan of the builder, no two sources, covers or masks read the same dealt word, but for the source and the cover of one lift, and
the check draws wires of its own. -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine
open large_engine.program

/-- The words that a vector draws, that a place reads after Deal and that the check reads as a cover, with their number. The cover of a lift by
elements goes with its source. -/
def nodeWords (n : Node) : List (Words × ℕ) := match n.op with | .Drawn x => [(x, n.count.val)] | _ => []
def stepWords (slots : ℕ) (s : Step) : List (Words × ℕ) := match s.kind with
  | .Gate x => [(x, s.count.val)]
  | .Lift _ _ _ _ z _ => z.toList.map (·, s.count.val)
  | .Values t x => [(x, (gives t slots s.ring s.count.val).2)]
def testWords (T : Test) : List (Words × ℕ) := T.rows.toList.map (·.cover, degreeOf T.ring)
def taken (P : Plan) : List (Words × ℕ) :=
  P.nodes.val.flatMap nodeWords ++ P.steps.val.flatMap (stepWords P.terms.slots.val) ++ P.tests.val.flatMap testWords
def Off (a b : Words × ℕ) : Prop := a.1.pool ≠ b.1.pool ∨ a.1.at.val + a.2 ≤ b.1.at.val ∨ b.1.at.val + b.2 ≤ a.1.at.val
/-- The sources of the check. -/
def testWires (T : Test) : List ℕ := (T.rows.toList.flatMap fun R => nats ([R.x0, R.y0] ++ R.masks.val ++ [R.beta, R.last])) ++ [T.form.val]

/-- The source of a lift. -/
def liftSource (s : Step) : List ℕ := match s.kind with | .Lift _ rho .. => [rho.val] | _ => []

/-- **Words lie apart**, but for the source and the cover of one lift. The sources of lifts differ, and those of the check differ from one another
and from all wires of the caller. The open vectors are those of the program but the source and the root of each lift. -/
def Apart : Prop := Words64 → ∀ c n, Built c n → ∀ P ∈ finish c, (taken P).Pairwise Off ∧ (P.steps.val.flatMap liftSource).Nodup ∧
  (P.tests.val.flatMap testWires).Nodup ∧ (∀ w ∈ P.tests.val.flatMap testWires, c.plan.nodes.val.length ≤ w) ∧
  ∀ w, Open P w ↔ w.val < c.plan.nodes.val.length ∧ ∀ s ∈ P.steps.val, IsLift s → w.val ∉ liftSource s ∧ w ≠ s.out

end Refine.LargeEngine.Build
