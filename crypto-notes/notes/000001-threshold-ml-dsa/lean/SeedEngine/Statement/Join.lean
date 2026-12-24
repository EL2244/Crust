import Common.Tools.Law
import Common.Tools.Mean

/-! # The engine on seeds: Join as a game

Each name has honest targets. A target that joins on a name sends a MAC toward each other target, and a target tests a sum of
the MACs toward it. The game counts the tests and allows any number for one target. MACs between honest targets are uniform values by name and ordered pair. MACs with a corrupt end are known,
and count as part of the reply. The program stands for the coordinator and the corrupt parties. The step from a PRF to uniform
values is not claimed here. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-- Names with their honest targets, and the group of MACs. -/
structure Joining (H : Type) where
  (Name M : Type)
  [names : Fintype Name] [group : AddCommGroup M] [fin : Fintype M]
  targets : Name → Finset H

attribute [instance] Joining.names Joining.group Joining.fin

namespace Joining
variable {H : Type} [Fintype H] (S : Joining H)

/-- Holder `j` joins on the name `x`, or holder `v` tests the reply `y` under `x`. -/
inductive Act
  | join (x : S.Name) (j : H)
  | test (x : S.Name) (v : H) (y : S.M)

/-- A join shows the MACs of `j` toward all holders, and a test shows its result. -/
@[reducible] def Ans : S.Act → Type
  | .join .. => H → S.M
  | .test .. => Prop

/-- The MACs by name, sender and receiver are uniform, and the state notes who has joined. A test holds if the reply is the sum
of the MACs of the other targets. If `strict` holds, it also needs that all of them have joined on this name. -/
def game (strict : Prop) : Env S.Act S.Ans where
  σ := (S.Name → H → H → S.M) × Set (S.Name × H)
  start := (unif _).map (·, ∅)
  answer
    | .join x j, s => .pure (s.1 x j, s.1, insert (x, j) s.2)
    | .test x v y, s =>
      .pure (y = ∑ j ∈ (S.targets x).erase v, s.1 x j v ∧ (strict → ∀ j ∈ (S.targets x).erase v, (x, j) ∈ s.2), s)

/-- The tests among the calls. -/
def tests : S.Act → Bool
  | .join .. => false
  | .test .. => true
end Joining

/-- **Join with `Q` tests** (the term `Q_t 2⁻²⁵⁶` of Theorem 1). For a program with at most `Q` tests, the chance of an event in the
protocol and its chance in the game where a test fails unless all other honest targets have joined on the same name differ by
at most `Q / |M|`. -/
def JoinTests : Prop := ∀ (H : Type) [Fintype H] (S : Joining H) (A : Prog S.Act S.Ans Prop) (Q : ℕ), A.Calls S.tests Q →
  (S.game False).law A True ≤ (S.game True).law A True + Q / Fintype.card S.M ∧
  (S.game True).law A True ≤ (S.game False).law A True + Q / Fintype.card S.M

end SeedEngine
