import RobustTools.Proof.BatchAcrossShades
import RobustTools.Proof.BatchAcrossCounts
/-! The wider engine under the layer: parties against simulator. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]

theorem across : Across := across_of (fun _ _ y₀ _ _ sure => shades y₀ sure) fun _ _ _ _ _ fine _ A N hN => countsP fine A N hN

end RobustTools.Proof.Batch
