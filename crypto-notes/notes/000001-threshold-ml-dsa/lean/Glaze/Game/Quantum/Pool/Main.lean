import Glaze.Game.Quantum.Proof.Pool.Bound
import Glaze.Game.Quantum.Proof.Pool.Drawn
import Glaze.Game.Quantum.Proof.Pool.Ends
import Glaze.Game.Quantum.Proof.Pool.Keyed
import Glaze.Game.Quantum.Proof.Pool.Laid
import Glaze.Game.Quantum.Proof.Pool.Measured
import Glaze.Game.Quantum.Proof.Pool.Parted
import Glaze.Game.Quantum.Proof.Pool.Salted
import Glaze.Game.Quantum.Proof.Pool.Tied
import Glaze.Game.Quantum.Proof.Pool.Top
import Glaze.Game.Quantum.Proof.Pool.ClerkCosts
import Glaze.Game.Quantum.Proof.Pool.Sizes
/-! # Glaze's pool against calls in superposition: the theorems -/
namespace Glaze.Game.Quantum
theorem realizes : Realizes :=
  Pool.realizes_of Pool.laid Pool.keyed Pool.salted Pool.measured Pool.bound Pool.drawn Pool.parted Pool.tied Pool.ends
theorem clerkCosts : ClerkCosts := Pool.clerkCosts
theorem poolPlayed : PoolPlayed := Pool.poolPlayed
theorem poolSizes : PoolSizes := Pool.poolSizes
theorem poolVoid : PoolVoid := Pool.poolVoid
end Glaze.Game.Quantum
