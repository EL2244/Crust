import SeedEngine.Proof.Game.Spread
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.Game.SumsSameTied
import SeedEngine.Proof.Game.SumsKnown
import SeedEngine.Proof.Game.SumsGlue
import SeedEngine.Proof.Game.SumsShare
/-! The files on sums, gathered: terms sum to true replies, and what lists, terms and wires read. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {W : G.World} {D : G.H → G.World} {S : Set G.H}

end SeedEngine.Proof.Game
