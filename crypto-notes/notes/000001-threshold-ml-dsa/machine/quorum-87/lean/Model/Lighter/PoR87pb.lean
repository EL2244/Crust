import Model.Lighter.PoCert87pb
import Model.Lighter.PoData87pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows87p
/-! Coefficients, terms and rest. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem coef87pb : coefOk row87p.p2 row87p.L m87pb c87pb.e = true := by decide +kernel
theorem row87pb_0 : c87pb.rowsOk 65536 0 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_1 : c87pb.rowsOk 65536 1 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_2 : c87pb.rowsOk 65536 2 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_3 : c87pb.rowsOk 65536 3 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_4 : c87pb.rowsOk 65536 4 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_5 : c87pb.rowsOk 65536 5 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_6 : c87pb.rowsOk 65536 6 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_7 : c87pb.rowsOk 65536 7 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_8 : c87pb.rowsOk 65536 8 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_9 : c87pb.rowsOk 65536 9 = true := Cert.rowsOk_of (by decide +kernel)
theorem row87pb_10 : c87pb.rowsOk 65536 10 = true := Cert.rowsOk_of (by decide +kernel)
theorem rest87pb : c87pb.restOk 65536 = true := by decide +kernel
theorem rows87pb : ∀ k, k < c87pb.rows.length → c87pb.rowsOk 65536 k = true
  | 0, _ => row87pb_0
  | 1, _ => row87pb_1
  | 2, _ => row87pb_2
  | 3, _ => row87pb_3
  | 4, _ => row87pb_4
  | 5, _ => row87pb_5
  | 6, _ => row87pb_6
  | 7, _ => row87pb_7
  | 8, _ => row87pb_8
  | 9, _ => row87pb_9
  | 10, _ => row87pb_10
  | _ + 11, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 11 _))
end Lighter.Po
