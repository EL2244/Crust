import Rime.Witness.Stock.Zero
namespace Rime.Live
set_option maxRecDepth 100000
theorem flat₈ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] [4, 4, 5, 5, 6, 6, 7, 8, 9, 12] := by decide +kernel
theorem flat₉ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10] [4, 5, 5, 5, 6, 6, 7, 8, 10] := by decide +kernel
theorem flat₁₀ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [4, 5, 5, 5, 6, 6, 7, 8, 10] := by decide +kernel
def gaussWidths : List ((ℕ × ℕ) × ℕ × ℕ) := [((13852, 256), 552, 256), ((13994, 256), 571, 256),
  ((14270, 256), 557, 256), ((14109, 256), 588, 256), ((16377, 256), 599, 256), ((14052, 256), 557, 256),
  ((14306, 256), 581, 256), ((32 * 216100000, 1), 216100000, 1), ((32 * 218400000, 1), 218400000, 1),
  ((32 * 151400000, 1), 151400000, 1), ((32 * 156700000, 1), 156700000, 1), ((32 * 161800000, 1), 161800000, 1),
  ((32 * 120600000, 1), 120600000, 1), ((32 * 127300000, 1), 127300000, 1), ((32 * 101200000, 1), 101200000, 1)]
theorem piece₀ : ∃ X, gaussianSample (13852, 256) (552, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₁ : ∃ X, gaussianSample (13994, 256) (571, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₂ : ∃ X, gaussianSample (14270, 256) (557, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₃ : ∃ X, gaussianSample (14109, 256) (588, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₄ : ∃ X, gaussianSample (16377, 256) (599, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₅ : ∃ X, gaussianSample (14052, 256) (557, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem piece₆ : ∃ X, gaussianSample (14306, 256) (581, 256) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem nonce₁₀ : ∃ X, gaussianSample (32 * 216100000, 1) (216100000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₁₁ : ∃ X, gaussianSample (32 * 218400000, 1) (218400000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₁₂ : ∃ X, gaussianSample (32 * 151400000, 1) (151400000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₆⟩
theorem nonce₁₃ : ∃ X, gaussianSample (32 * 156700000, 1) (156700000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₈⟩
theorem nonce₁₄ : ∃ X, gaussianSample (32 * 161800000, 1) (161800000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₄⟩
theorem nonce₁₅ : ∃ X, gaussianSample (32 * 120600000, 1) (120600000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₉⟩
theorem nonce₁₆ : ∃ X, gaussianSample (32 * 127300000, 1) (127300000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁₀⟩
theorem nonce₁₇ : ∃ X, gaussianSample (32 * 101200000, 1) (101200000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₇⟩
theorem gauss_zero : ∀ v ∈ gaussWidths, ∃ X, gaussianSample v.1 v.2 X = some 0 := by
  simp only [gaussWidths, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨piece₀, piece₁, piece₂, piece₃, piece₄, piece₅, piece₆, nonce₁₀, nonce₁₁, nonce₁₂, nonce₁₃, nonce₁₄, nonce₁₅,
    nonce₁₆, nonce₁₇⟩
end Rime.Live
