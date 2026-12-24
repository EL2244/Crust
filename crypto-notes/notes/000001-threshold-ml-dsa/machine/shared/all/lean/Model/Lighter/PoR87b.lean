import Model.Lighter.PoCert87b
import Model.Lighter.PoData87b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef87b : coefOk row87.p2 row87.L m87b c87b.e = true := by decide +kernel
theorem row87b_0 : c87b.rowsOk 65536 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_1 : c87b.rowsOk 65536 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_2 : c87b.rowsOk 65536 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_3 : c87b.rowsOk 65536 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_4 : c87b.rowsOk 65536 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_5 : c87b.rowsOk 65536 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_6 : c87b.rowsOk 65536 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_7 : c87b.rowsOk 65536 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_8 : c87b.rowsOk 65536 8 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_9 : c87b.rowsOk 65536 9 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87b_10 : c87b.rowsOk 65536 10 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest87b : c87b.restOk 65536 = true := by decide +kernel
theorem rows87b : ∀ k, k < c87b.rows.length → c87b.rowsOk 65536 k = true
  | 0, _ => row87b_0
  | 1, _ => row87b_1
  | 2, _ => row87b_2
  | 3, _ => row87b_3
  | 4, _ => row87b_4
  | 5, _ => row87b_5
  | 6, _ => row87b_6
  | 7, _ => row87b_7
  | 8, _ => row87b_8
  | 9, _ => row87b_9
  | 10, _ => row87b_10
  | _ + 11, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 11 _))
end Lighter.Po
