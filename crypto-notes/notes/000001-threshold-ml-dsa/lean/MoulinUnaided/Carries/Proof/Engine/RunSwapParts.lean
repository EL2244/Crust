import Moulin.Proof.Engine.RunSwapParts
import MoulinUnaided.Carries.Statement.Solvers
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G}
variable {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G} {i : ℕ} {x : FirstDraws G} {k k' : Cont G} {a : Run G}
theorem hides_hybridC (π : Trapdoor G) (n : ℕ) (own back) : (hybridC (F := F) ρ s π n own back).Hides where
  read _ _ _ _ _ _ h := read_swap π h _
  read_own _ _ _ _ _ := rfl
  points _ _ _ _ _ := points_swap _
  gate w i x k c a v := by
    simp only [hybridC, realC, World.entry, kept_swap, funext (holds_swap (w := w) (i := i) (x := x) (k := k) a.dg), boxed_swap]
  gate_own _ _ _ _ _ _ := by simp only [hybridC, realC, World.entry, boxed_own]; simp only [Run.swap]
  stops _ _ _ _ := by simp only [hybridC, Run.swap, Run.Leads, Run.sums]
end Moulin.Engine
