import Sylvanite.Spec.Lemmas.Code.ApiLenCode
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.Erase
/-! The functions `sizes.short_key` and `sizes.evaluation_key` of sizes.rs as formulas on natural numbers. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

variable {s : params.Suite} (h : Tame s)
include h

theorem short_spec : sizes.short_key s ⦃ r => r.val = (sizesN s).short ⦄ := by
  unfold sizes.short_key params.DIGEST_BYTES
  step with body_len_spec h as ⟨a, e, l⟩
  step as ⟨x, f⟩
  step as ⟨y, f'⟩
  simp only [sizesN]; omega

theorem ek_spec : sizes.evaluation_key s ⦃ r => r.val = (sizesN s).ek ⦄ := by
  have := h.2.1.2.2.2.2.1
  unfold sizes.evaluation_key params.DIGEST_BYTES params.FP_BYTES
  step as ⟨w, e⟩
  step as ⟨x, f⟩
  step as ⟨y, f'⟩
  simp only [sizesN]; omega

end Sylvanite.Impl.Api
