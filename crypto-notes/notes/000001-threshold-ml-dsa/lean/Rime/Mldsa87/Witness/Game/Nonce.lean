import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Masked.Witness.Live.Text
import Rime.Mldsa87.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Rime.Mldsa87.Live (Width Zeroed zeroed)
set_option maxRecDepth 100000
theorem nonce₀ : Zeroed ((32 * 194400000, 1), 194400000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₁ : Zeroed ((32 * 199400000, 1), 199400000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₂ : Zeroed ((32 * 201900000, 1), 201900000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₃ : Zeroed ((32 * 204500000, 1), 204500000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₄ : Zeroed ((32 * 139600000, 1), 139600000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₅ : Zeroed ((32 * 144900000, 1), 144900000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₆ : Zeroed ((32 * 146700000, 1), 146700000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₇ : Zeroed ((32 * 111300000, 1), 111300000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₈ : Zeroed ((32 * 116700000, 1), 116700000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nonce₉ : Zeroed ((32 * 93400000, 1), 93400000, 1) := zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def nonceWidths : List Width := Live.widths ++ [((32 * 194400000, 1), 194400000, 1), ((32 * 199400000, 1), 199400000, 1),
  ((32 * 201900000, 1), 201900000, 1), ((32 * 204500000, 1), 204500000, 1), ((32 * 139600000, 1), 139600000, 1),
  ((32 * 144900000, 1), 144900000, 1), ((32 * 146700000, 1), 146700000, 1), ((32 * 111300000, 1), 111300000, 1),
  ((32 * 116700000, 1), 116700000, 1), ((32 * 93400000, 1), 93400000, 1)]
theorem nonce_zeroed : ∀ v ∈ nonceWidths, Zeroed v := by
  refine List.forall_mem_append.2 ⟨Live.samp_zero, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨nonce₀, nonce₁, nonce₂, nonce₃, nonce₄, nonce₅, nonce₆, nonce₇, nonce₈, nonce₉⟩
end Rime.Mldsa87.MaskedForm.Witness
