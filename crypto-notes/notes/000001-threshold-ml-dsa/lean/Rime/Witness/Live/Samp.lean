import Rime.Witness.Live.SampBase
namespace Rime.Live
set_option maxRecDepth 100000
theorem flat₀ : Flat [] [] := by decide +kernel
theorem flat₁ : Flat [4, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10] [4, 4, 5, 5, 5, 6, 7, 8, 9, 11] := by decide +kernel
theorem flat₂ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 8, 10] [4, 4, 5, 5, 6, 6, 7, 8, 9, 11] := by decide +kernel
theorem flat₃ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [4, 4, 5, 5, 5, 6, 7, 7, 9, 10] := by decide +kernel
theorem zero₁ : ∃ X, gaussianSample (13998, 256) (552, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem zero₂ : ∃ X, gaussianSample (14689, 256) (557, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem zero₃ : ∃ X, gaussianSample (32 * 213400000, 1) (213400000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem zero₄ : ∃ X, gaussianSample (32 * 210000000, 1) (210000000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem zero₅ : ∃ X, gaussianSample (32 * 240400000, 1) (240400000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem zero₆ : ∃ X, gaussianSample (32 * 190800000, 1) (190800000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₂⟩
theorem zero₇ : ∃ X, gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₃⟩
end Rime.Live
