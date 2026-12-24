import Mathlib

open scoped ENNReal Classical

namespace Rime.Lemmas.Tokens

noncomputable def bern (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    simp [add_tsub_cancel_of_le (min_le_right p 1)])

noncomputable def mix {α : Type} (p : ℝ) (μ ν : PMF α) : PMF α :=
  (bern (ENNReal.ofReal p)).bind fun b => if b then μ else ν

end Rime.Lemmas.Tokens
