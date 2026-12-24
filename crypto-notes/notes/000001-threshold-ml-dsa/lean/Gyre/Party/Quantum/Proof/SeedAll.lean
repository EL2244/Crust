import Gyre.Party.Quantum.Proof.SeedTop
import Gyre.Party.Quantum.Proof.SeedMix
import Gyre.Party.Quantum.Proof.SeedDraw
import Gyre.Party.Quantum.Proof.SeedAhead
import Gyre.Party.Quantum.Proof.SeedHideTop
import Gyre.Party.Quantum.Proof.SeedClose
/-! # Seeds against quantum queries -/
namespace Gyre.Party.Seeds.Lifted
theorem seedsBy : Drawn.SeedsBy := seedsBy_of begins mixes draws ahead (hidden_of draws) closes
end Gyre.Party.Seeds.Lifted
