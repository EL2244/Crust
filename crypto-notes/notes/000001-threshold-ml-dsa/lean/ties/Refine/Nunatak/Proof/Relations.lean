import Refine.Nunatak.Proof.RelationsBinds
import Refine.Nunatak.Proof.RelationsTables
import Refine.Nunatak.Proof.RelationsAssemble
/-! # The relations of the proofs of the adder -/
namespace Refine.Nunatak

theorem relations : Relations where
  counts := shape_spec
  dealer := dealer_part_spec
  signerDealer := signer_dealer_spec
  signerPeer := signer_peer_spec
  table := table_spec
  laneShape := lane_shape_spec
  tables := tables_spec
theorem tied : Tied := ⟨relations, assembles, binds, bindsSigner⟩

end Refine.Nunatak
