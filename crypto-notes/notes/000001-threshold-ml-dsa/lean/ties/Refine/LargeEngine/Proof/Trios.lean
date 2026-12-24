import Refine.LargeEngine.Proof.Trios.Small
namespace Refine.LargeEngine.Proof
theorem trios_holds : Trios := fun w t v =>
  have : Fact Refine.SeedEngine.Words64 := ⟨w⟩
  ⟨fun κ words h => Wedge.serves_spec t κ words v h, fun keys me rid hme h => Wedge.streams_spec keys t me rid v hme h⟩
end Refine.LargeEngine.Proof
