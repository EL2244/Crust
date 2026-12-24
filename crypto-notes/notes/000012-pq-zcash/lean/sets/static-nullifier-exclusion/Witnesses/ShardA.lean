import Witnesses.Shard
/-! Parts 0 to 10 of the table, checked by the kernel. -/
set_option Elab.async false
namespace Link.Witness
theorem c0 : Chunk 0 := by unfold Chunk; fast_hash; decide +kernel
theorem c1 : Chunk 1 := by unfold Chunk; fast_hash; decide +kernel
theorem c2 : Chunk 2 := by unfold Chunk; fast_hash; decide +kernel
theorem c3 : Chunk 3 := by unfold Chunk; fast_hash; decide +kernel
theorem c4 : Chunk 4 := by unfold Chunk; fast_hash; decide +kernel
theorem c5 : Chunk 5 := by unfold Chunk; fast_hash; decide +kernel
theorem c6 : Chunk 6 := by unfold Chunk; fast_hash; decide +kernel
theorem c7 : Chunk 7 := by unfold Chunk; fast_hash; decide +kernel
theorem c8 : Chunk 8 := by unfold Chunk; fast_hash; decide +kernel
theorem c9 : Chunk 9 := by unfold Chunk; fast_hash; decide +kernel
theorem c10 : Chunk 10 := by unfold Chunk; fast_hash; decide +kernel
end Link.Witness
