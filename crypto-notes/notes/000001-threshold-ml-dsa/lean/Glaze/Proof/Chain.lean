import Glaze.Proof.ChainHops
import Glaze.Proof.Totals
import Glaze.Proof.Masked
/-! # Glaze: the chain of games, with the tosses and the masks proved -/
namespace Glaze.Proof

theorem chain : Chain := chain_of manyPools masked
theorem chainSampled : ChainSampled := chainSampled_of manyPools masked

end Glaze.Proof
