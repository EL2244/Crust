import Model.Lighter.PoCert44pb
import Model.Lighter.PoData44pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows44p
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef44pb : coefOk row44p.p2 row44p.L m44pb c44pb.e = true := by decide +kernel
theorem row44pb_0 : c44pb.rowsOk 32768 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pb_1 : c44pb.rowsOk 32768 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pb_2 : c44pb.rowsOk 32768 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pb_3 : c44pb.rowsOk 32768 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pb_4 : c44pb.rowsOk 32768 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row44pb_5 : c44pb.rowsOk 32768 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest44pb : c44pb.restOk 32768 = true := by decide +kernel
theorem rows44pb : ∀ k, k < c44pb.rows.length → c44pb.rowsOk 32768 k = true
  | 0, _ => row44pb_0
  | 1, _ => row44pb_1
  | 2, _ => row44pb_2
  | 3, _ => row44pb_3
  | 4, _ => row44pb_4
  | 5, _ => row44pb_5
  | _ + 6, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 6 _))
end Lighter.Po
