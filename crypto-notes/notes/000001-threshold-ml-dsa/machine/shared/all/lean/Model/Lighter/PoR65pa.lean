import Model.Lighter.PoCert65pa
import Model.Lighter.PoData65pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef65pa : coefOk row65p.p1 row65p.L m65pa c65pa.e = true := by decide +kernel
theorem row65pa_0 : c65pa.rowsOk 40960 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_1 : c65pa.rowsOk 40960 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_2 : c65pa.rowsOk 40960 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_3 : c65pa.rowsOk 40960 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_4 : c65pa.rowsOk 40960 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_5 : c65pa.rowsOk 40960 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pa_6 : c65pa.rowsOk 40960 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest65pa : c65pa.restOk 40960 = true := by decide +kernel
theorem rows65pa : ∀ k, k < c65pa.rows.length → c65pa.rowsOk 40960 k = true
  | 0, _ => row65pa_0
  | 1, _ => row65pa_1
  | 2, _ => row65pa_2
  | 3, _ => row65pa_3
  | 4, _ => row65pa_4
  | 5, _ => row65pa_5
  | 6, _ => row65pa_6
  | _ + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 _))
end Lighter.Po
