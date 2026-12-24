import Model.Lighter.RowsOk
import Model.Lighter.Nums87p
import Model.Lighter.Wide
/-! Plain facts on the row of rank one for ML-DSA-87. -/
namespace Lighter
theorem ok87p : row87p.Ok :=
  ⟨Pa.ok_of (by decide +kernel) (by decide +kernel), Pa.ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩
theorem fits87p : num87p.Fits := by decide +kernel
theorem cuts87p : num87p.Cuts := Pa.cuts_of (by decide +kernel)
theorem Br.chk87p : ∀ f, f < 63 → Br.wideOk row87p (f + 1) = true := by decide +kernel
theorem wide87p : row87p.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk87p
end Lighter
