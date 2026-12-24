import Model.Lighter.PoCert44b
import Model.Lighter.PoData44b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef44b : coefOk row44.p2 row44.L m44b c44b.e = true := by decide +kernel
theorem row44b_0 : c44b.rowsOk 32768 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_1 : c44b.rowsOk 32768 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_2 : c44b.rowsOk 32768 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_3 : c44b.rowsOk 32768 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_4 : c44b.rowsOk 32768 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_5 : c44b.rowsOk 32768 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44b_6 : c44b.rowsOk 32768 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest44b : c44b.restOk 32768 = true := by decide +kernel
theorem rows44b : ∀ k, k < c44b.rows.length → c44b.rowsOk 32768 k = true
  | 0, _ => row44b_0
  | 1, _ => row44b_1
  | 2, _ => row44b_2
  | 3, _ => row44b_3
  | 4, _ => row44b_4
  | 5, _ => row44b_5
  | 6, _ => row44b_6
  | _ + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 _))
end Lighter.Po
