import Refine.Gauss.Proof.Words
/-! # The crate gauss refines the model's sampler -/
namespace Refine.Gauss
theorem refines : Claim :=
  ⟨⟨IsShape, new_spec, fun _ _ _ _ _ h => ⟨blocks_spec h, sample_spec h⟩⟩,
    ⟨IsPlanes, planes_new_spec, fun _ _ _ h => ⟨planes_words_spec h, planes_sample_spec h⟩⟩, agrees, rows_fit⟩
end Refine.Gauss
