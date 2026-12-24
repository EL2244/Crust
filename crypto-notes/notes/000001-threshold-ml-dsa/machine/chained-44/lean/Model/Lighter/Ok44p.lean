import Model.Lighter.PaOk
import Model.Lighter.Nums44p
import Model.Lighter.BrWide
/-! Plain facts on the row of rank one for ML-DSA-44. -/
namespace Lighter
theorem ok44p : row44p.Ok :=
  ⟨Pa.ok_of (by decide +kernel) (by decide +kernel), Pa.ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩
theorem fits44p : num44p.Fits := by decide +kernel
theorem cuts44p : num44p.Cuts := Pa.cuts_of (by decide +kernel)
theorem Br.chk44p : ∀ f, f < 63 → Br.wideOk row44p (f + 1) = true := by decide +kernel
theorem wide44p : row44p.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk44p
end Lighter
