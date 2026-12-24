import Refine.Rime.Laws
import Refine.Rime87.Statement.Outside
/-! # The three outside calls of shaped nonces need no law -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Laws
open Rime.Tie.Laws (reshaped)

/-- `Computes` holds whatever these calls do, so each claim under it holds also where they panic. -/
theorem free (Y X : rime.Ext) (φ : Fns) {ρ κ} (O : Oracles φ (ρ := ρ) κ) (h : Computes (X := X) φ O) :
    Computes (X := reshaped X Y) φ O :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l⟩ := h; @Computes.mk (reshaped X Y) _ _ _ _ a b c d e f g i j k l
end Rime.Mldsa87.MaskedForm.Tie.Laws
