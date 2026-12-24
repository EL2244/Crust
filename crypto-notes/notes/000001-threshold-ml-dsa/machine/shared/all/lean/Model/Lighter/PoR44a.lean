import Model.Lighter.PoCert44a
import Model.Lighter.PoData44a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef44a : coefOk row44.p1 row44.L m44a c44a.e = true := by decide +kernel
theorem row44a_0 : c44a.rowsOk 32768 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_1 : c44a.rowsOk 32768 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_2 : c44a.rowsOk 32768 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_3 : c44a.rowsOk 32768 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_4 : c44a.rowsOk 32768 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_5 : c44a.rowsOk 32768 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44a_6 : c44a.rowsOk 32768 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest44a : c44a.restOk 32768 = true := by decide +kernel
theorem rows44a : ∀ k, k < c44a.rows.length → c44a.rowsOk 32768 k = true
  | 0, _ => row44a_0
  | 1, _ => row44a_1
  | 2, _ => row44a_2
  | 3, _ => row44a_3
  | 4, _ => row44a_4
  | 5, _ => row44a_5
  | 6, _ => row44a_6
  | _ + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 _))
end Lighter.Po
