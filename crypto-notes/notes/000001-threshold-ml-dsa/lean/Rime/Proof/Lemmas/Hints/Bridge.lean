import Rime.Proof.Lemmas.Hints.Meas

open MeasureTheory ProbabilityTheory Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Rime.Lemmas.Hints

attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def Dl (C : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) : Matrix ι ι ℝ := Cᵀ * Γ⁻¹ * C

noncomputable def linK (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) : Kernel (E ι) (E κ) :=
  gaussK (fun V => mv M V) (fun _ => S) (mv M).continuous.measurable (MeasM.const S)

instance (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) : IsMarkovKernel (linK M S) := by
  unfold linK; infer_instance

lemma linK_apply (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) (V : E ι) : linK M S V = N (mv M V) S := rfl

end Rime.Lemmas.Hints
