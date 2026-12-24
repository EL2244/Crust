import NistP.Models.P384Adx.Mul
import NistP.Formulas.Shipped.Odd63Jacobian
/-! # The table from a point in Jacobian coordinates -/
namespace NistP.Models.P384Adx
open NistP.Formulas

theorem tableOk_jacobian {P : P384.Point} {X Y Z : P384.F} (hP : Rep.jac P X Y Z) : TableOk P (odd_63_jacobian.prog.eval [X, Y, Z]) := by
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, x33, u33, x35, u35, x37, u37, x39, u39, x41, u41, x43, u43, x45, u45, x47, u47, x49, u49, x51, u51, x53, u53, x55, u55, x57, u57, x59, u59, x61, u61, x63, u63, F, e⟩ := odd_63_jacobian.shape X Y Z
  have nz := fun m h0 h => P384.small_smul_ne (hP.elim fun _ h => h.elim fun _ h => h.1.ne_zero) (m := m) h0 h
  have h := odd_63_jacobian.correct two_ne384 three_ne384 hP e
    (nz 48 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)) (nz 33 (by norm_num) (by norm_num)) (nz 35 (by norm_num) (by norm_num)) (nz 37 (by norm_num) (by norm_num)) (nz 39 (by norm_num) (by norm_num)) (nz 41 (by norm_num) (by norm_num)) (nz 43 (by norm_num) (by norm_num)) (nz 45 (by norm_num) (by norm_num)) (nz 47 (by norm_num) (by norm_num)) (nz 49 (by norm_num) (by norm_num)) (nz 51 (by norm_num) (by norm_num)) (nz 53 (by norm_num) (by norm_num)) (nz 55 (by norm_num) (by norm_num)) (nz 57 (by norm_num) (by norm_num)) (nz 59 (by norm_num) (by norm_num)) (nz 61 (by norm_num) (by norm_num)) (nz 63 (by norm_num) (by norm_num))
  rw [e]
  exact tableOk_of_list h

end NistP.Models.P384Adx
