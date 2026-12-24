import Seed.Proof.PhaseSim
import Seed.Proof.PhaseBlame
/-! # The keys phase: all claims -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl]
theorem claim (w : Game F A K G Col I V Dg Tl Root k f) : w.Claim :=
  fun _ _ _ hw => ⟨orderly hw, trueValues hw, simulated hw⟩
end Seed.Phase.Game
