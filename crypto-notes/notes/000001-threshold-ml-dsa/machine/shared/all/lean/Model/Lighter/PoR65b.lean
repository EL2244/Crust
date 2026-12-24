import Model.Lighter.PoCert65b
import Model.Lighter.PoData65b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef65b : coefOk row65.p2 row65.L m65b c65b.e = true := by decide +kernel
theorem row65b_0 : c65b.rowsOk 49152 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_1 : c65b.rowsOk 49152 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_2 : c65b.rowsOk 49152 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_3 : c65b.rowsOk 49152 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_4 : c65b.rowsOk 49152 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_5 : c65b.rowsOk 49152 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_6 : c65b.rowsOk 49152 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_7 : c65b.rowsOk 49152 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_8 : c65b.rowsOk 49152 8 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65b_9 : c65b.rowsOk 49152 9 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest65b : c65b.restOk 49152 = true := by decide +kernel
theorem rows65b : ∀ k, k < c65b.rows.length → c65b.rowsOk 49152 k = true
  | 0, _ => row65b_0
  | 1, _ => row65b_1
  | 2, _ => row65b_2
  | 3, _ => row65b_3
  | 4, _ => row65b_4
  | 5, _ => row65b_5
  | 6, _ => row65b_6
  | 7, _ => row65b_7
  | 8, _ => row65b_8
  | 9, _ => row65b_9
  | _ + 10, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 10 _))
end Lighter.Po
