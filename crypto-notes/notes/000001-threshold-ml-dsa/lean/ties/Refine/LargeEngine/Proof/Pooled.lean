import Refine.LargeEngine.Proof.Supply.Pools
namespace Refine.LargeEngine.Proof
open Supply
theorem pooled_holds : Pooled := fun W => have : Fact SeedEngine.Words64 := ⟨W⟩
  ⟨fun code => ⟨parts_spec code, ring_eq code⟩, fun t ht => ⟨groups_spec t ht, first_spec t ht, streams_spec t⟩⟩
end Refine.LargeEngine.Proof
