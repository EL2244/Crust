import RobustTools.Proof.BatchAcrossJoin
import RobustTools.Proof.BatchAcrossMarkKept
import RobustTools.Proof.BatchAcrossMarkSpoil
/-! The shadow serves. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]

theorem shades (y₀ : G.Entry) {X : G.Profile} {M : G.Program → G.Matching} (sure : Sure X M) : Shades y₀ X M :=
  ⟨fun hs hk c => commutes sure hs hk c, fun _ _ _ => bad_mark, fun hs hk c => kept_step sure hs hk c⟩

end RobustTools.Proof.Batch
