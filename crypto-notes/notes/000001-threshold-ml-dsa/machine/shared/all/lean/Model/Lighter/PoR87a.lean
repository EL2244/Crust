import Model.Lighter.PoCert87a
import Model.Lighter.PoData87a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef87a : coefOk row87.p1 row87.L m87a c87a.e = true := by decide +kernel
theorem row87a_0 : c87a.rowsOk 57344 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_1 : c87a.rowsOk 57344 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_2 : c87a.rowsOk 57344 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_3 : c87a.rowsOk 57344 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_4 : c87a.rowsOk 57344 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_5 : c87a.rowsOk 57344 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_6 : c87a.rowsOk 57344 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_7 : c87a.rowsOk 57344 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87a_8 : c87a.rowsOk 57344 8 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest87a : c87a.restOk 57344 = true := by decide +kernel
theorem rows87a : ∀ k, k < c87a.rows.length → c87a.rowsOk 57344 k = true
  | 0, _ => row87a_0
  | 1, _ => row87a_1
  | 2, _ => row87a_2
  | 3, _ => row87a_3
  | 4, _ => row87a_4
  | 5, _ => row87a_5
  | 6, _ => row87a_6
  | 7, _ => row87a_7
  | 8, _ => row87a_8
  | _ + 9, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 9 _))
end Lighter.Po
