import Refine.Serac.Statement.Bounded
/-! # The groups of the code in the model

The model draws each block apart, so a group of dealt values must lie in one block. The code draws the blocks of a stage together. The two agree on the rows with up
to five signers, where a group is one place or, at 5 of 9, lies in a stage that is one block. On the other three rows they differ. These claims lie outside Claim. -/
noncomputable section
namespace Refine.Serac
open Aeneas.Std Rust serac
open serac.profile (Profile)
open Refine.NunatakCores (block groups)
open _root_.MoulinCores (Engine Place)
open Terms (Models blockAt)

/-- The places i and j lie in one group of dealt values of the code. -/
def SameGroup (p : Profile) (i j : Place) : Prop := let n := block p.cores
  i.val / n = j.val / n ∧ i.val % n % groups p.cores n = j.val % n % groups p.cores n
/-- The places i and j lie in one block of the code. -/
def SameBlock (p : Profile) (i j : Place) : Prop := i.val / block p.cores = j.val / block p.cores ∧ ∀ S, blockAt p S i.val = blockAt p S j.val

/-- **With up to five signers, the instance has the groups and the blocks of the code.** -/
def AsCoded : Prop := ∀ p x, Row p → IsNoise x p → T p ≤ 5 → ∃ e π, Cuts p e ∧ e.Ok π.r π.r₂ ∧ e.Serves π ∧ Models p (e.onto π) ∧ π.dev = (chains x).dev ∧
  (∀ i j, (e.seat i).1 = (e.seat j).1 ↔ SameGroup p i j) ∧ (∀ i j, π.slot i = π.slot j ↔ SameBlock p i j) ∧ π.slot.Surjective

/-- **At 7 of 10, 9 of 13 and 17 of 25, two places of one group have different openers,** so no engine with the groups of the code serves a profile of the row. -/
def Crossed : Prop := ∀ p, Row p → 5 < T p → (∃ S i j, Chosen p S ∧ SameGroup p i j ∧ (blockAt p S i.val).2.2 ≠ (blockAt p S j.val).2.2) ∧
  ∀ π, Models p π → ∀ e : Engine, (∀ i j, SameGroup p i j → (e.seat i).1 = (e.seat j).1) → ¬ e.Serves π

end Refine.Serac
