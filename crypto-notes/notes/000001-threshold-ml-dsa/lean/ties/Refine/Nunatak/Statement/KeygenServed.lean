import Refine.Nunatak.Statement.KeygenBodies
import Refine.Nunatak.Statement.KeygenGame
/-!
# The game of key generation has outside calls at the design's hashes

Under the premises of Statement.KeygenBodies, the game on the code (Statement.KeygenGame) runs with KMAC's streams for the
records and the links, and with the given ML-KEM.
-/
namespace Refine.Nunatak.Keygen

def KeygenServed : Prop := AmpleKeygen → ∀ kem pk en de, @KemRuns kem pk en de →
  ∃ H, IsDesign H pk en de ∧ Nonempty (Game.Outside H)

end Refine.Nunatak.Keygen
