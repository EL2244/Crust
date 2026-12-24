import Model.Lighter.PoCert87pa
import Model.Lighter.PoData87pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows87p
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef87pa : coefOk row87p.p1 row87p.L m87pa c87pa.e = true := by decide +kernel
theorem row87pa_0 : c87pa.rowsOk 57344 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_1 : c87pa.rowsOk 57344 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_2 : c87pa.rowsOk 57344 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_3 : c87pa.rowsOk 57344 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_4 : c87pa.rowsOk 57344 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_5 : c87pa.rowsOk 57344 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_6 : c87pa.rowsOk 57344 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_7 : c87pa.rowsOk 57344 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pa_8 : c87pa.rowsOk 57344 8 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest87pa : c87pa.restOk 57344 = true := by decide +kernel
theorem rows87pa : ∀ k, k < c87pa.rows.length → c87pa.rowsOk 57344 k = true
  | 0, _ => row87pa_0
  | 1, _ => row87pa_1
  | 2, _ => row87pa_2
  | 3, _ => row87pa_3
  | 4, _ => row87pa_4
  | 5, _ => row87pa_5
  | 6, _ => row87pa_6
  | 7, _ => row87pa_7
  | 8, _ => row87pa_8
  | _ + 9, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 9 _))
end Lighter.Po
