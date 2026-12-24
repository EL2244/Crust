import Model.Lighter.PoCert65pb
import Model.Lighter.PoData65pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef65pb : coefOk row65p.p2 row65p.L m65pb c65pb.e = true := by decide +kernel
theorem row65pb_0 : c65pb.rowsOk 49152 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_1 : c65pb.rowsOk 49152 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_2 : c65pb.rowsOk 49152 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_3 : c65pb.rowsOk 49152 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_4 : c65pb.rowsOk 49152 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_5 : c65pb.rowsOk 49152 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_6 : c65pb.rowsOk 49152 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row65pb_7 : c65pb.rowsOk 49152 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest65pb : c65pb.restOk 49152 = true := by decide +kernel
theorem rows65pb : ∀ k, k < c65pb.rows.length → c65pb.rowsOk 49152 k = true
  | 0, _ => row65pb_0
  | 1, _ => row65pb_1
  | 2, _ => row65pb_2
  | 3, _ => row65pb_3
  | 4, _ => row65pb_4
  | 5, _ => row65pb_5
  | 6, _ => row65pb_6
  | 7, _ => row65pb_7
  | _ + 8, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 8 _))
end Lighter.Po
