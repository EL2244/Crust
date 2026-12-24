import Model.Lighter.PoCert44pa
import Model.Lighter.PoData44pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows44p
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef44pa : coefOk row44p.p1 row44p.L m44pa c44pa.e = true := by decide +kernel
theorem row44pa_0 : c44pa.rowsOk 32768 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_1 : c44pa.rowsOk 32768 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_2 : c44pa.rowsOk 32768 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_3 : c44pa.rowsOk 32768 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_4 : c44pa.rowsOk 32768 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_5 : c44pa.rowsOk 32768 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pa_6 : c44pa.rowsOk 32768 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest44pa : c44pa.restOk 32768 = true := by decide +kernel
theorem rows44pa : ∀ k, k < c44pa.rows.length → c44pa.rowsOk 32768 k = true
  | 0, _ => row44pa_0
  | 1, _ => row44pa_1
  | 2, _ => row44pa_2
  | 3, _ => row44pa_3
  | 4, _ => row44pa_4
  | 5, _ => row44pa_5
  | 6, _ => row44pa_6
  | _ + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 _))
end Lighter.Po
