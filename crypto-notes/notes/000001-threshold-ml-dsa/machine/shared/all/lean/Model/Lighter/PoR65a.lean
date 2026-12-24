import Model.Lighter.PoCert65a
import Model.Lighter.PoData65a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef65a : coefOk row65.p1 row65.L m65a c65a.e = true := by decide +kernel
theorem row65a_0 : c65a.rowsOk 40960 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_1 : c65a.rowsOk 40960 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_2 : c65a.rowsOk 40960 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_3 : c65a.rowsOk 40960 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_4 : c65a.rowsOk 40960 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_5 : c65a.rowsOk 40960 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65a_6 : c65a.rowsOk 40960 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest65a : c65a.restOk 40960 = true := by decide +kernel
theorem rows65a : ∀ k, k < c65a.rows.length → c65a.rowsOk 40960 k = true
  | 0, _ => row65a_0
  | 1, _ => row65a_1
  | 2, _ => row65a_2
  | 3, _ => row65a_3
  | 4, _ => row65a_4
  | 5, _ => row65a_5
  | 6, _ => row65a_6
  | _ + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 _))
end Lighter.Po
