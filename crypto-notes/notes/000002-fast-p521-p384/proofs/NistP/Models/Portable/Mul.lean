import NistP.Models.Portable.Ladder
import NistP.Formulas.Shipped.OddMultiples63
import NistP.Scalar.WindowSchemes
import NistP.Spec.P521

/-! # The portable `[k]P` -/
namespace NistP.Models.Portable
open NistP.Formulas

/-- The field-level model of the routine, with `m + 1` digits: the table, then the ladder. -/
def coreMul {F : Type} [CommRing F] (n m : ℕ) (half : F) (k : ℕ) (x y : F) : List F :=
  ladder half (odd_multiples_63.prog.eval [x, y, half]) m (recode n k).1 (recode n k).2

theorem tableOk (C : Curve) {half x y : C.F} (hh : 2 * half = 1) {P : C.Point} (hP : IsAff P x y) :
    TableOk P (odd_multiples_63.prog.eval [x, y, half]) := by
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15,
    x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31,
    x33, u33, x35, u35, x37, u37, x39, u39, x41, u41, x43, u43, x45, u45, x47, u47,
    x49, u49, x51, u51, x53, u53, x55, u55, x57, u57, x59, u59, x61, u61, x63, u63, F, e⟩ := odd_multiples_63.shape x y half
  have nz := fun m h0 h => C.small_smul_ne hP.ne_zero (m := m) h0 h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
    odd_multiples_63.correct C.two_ne' C.three_ne' hh ⟨x, y, hP, rfl, rfl⟩ e
      (nz 48 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num))
      (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num))
      (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num))
      (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num))
      (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num))
      (nz 33 (by norm_num) (by norm_num)) (nz 35 (by norm_num) (by norm_num)) (nz 37 (by norm_num) (by norm_num))
      (nz 39 (by norm_num) (by norm_num)) (nz 41 (by norm_num) (by norm_num)) (nz 43 (by norm_num) (by norm_num))
      (nz 45 (by norm_num) (by norm_num)) (nz 47 (by norm_num) (by norm_num)) (nz 49 (by norm_num) (by norm_num))
      (nz 51 (by norm_num) (by norm_num)) (nz 53 (by norm_num) (by norm_num)) (nz 55 (by norm_num) (by norm_num))
      (nz 57 (by norm_num) (by norm_num)) (nz 59 (by norm_num) (by norm_num)) (nz 61 (by norm_num) (by norm_num))
      (nz 63 (by norm_num) (by norm_num))
  rw [e]
  intro i hi
  interval_cases i
  · simpa using h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31

theorem coreMul_of_scheme (C : Curve) (s : OddScheme C.n) (m : ℕ) (hc : ∀ k, recode C.n k = s.choose k) (hw : s.w = 6)
    (h : s.bound >>> 6 + 2 ^ 7 < C.n ∧ s.bound + 2 ^ 7 < 3 * C.n ∧ s.bound < 2 ^ (6 * (m + 1)))
    {half x y : C.F} (hh : 2 * half = 1) {P : C.Point} (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < C.n) :
    ∃ X Y Z, coreMul C.n m half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have hs := s.safe k h0 hk
  rw [hw] at hs
  rw [coreMul, hc, ← smul_of_choice (C.addOrderOf_eq hP.ne_zero) (s.congr k h0 hk)]
  exact ladder_correct C hh hP.ne_zero (tableOk C hh hP) hs s.n_odd h.1 h.2.1 (hs.le.trans_lt h.2.2) _

/-- STATUS: P-384, the portable design: for every finite point `P` and `1 ≤ k < n` the field-level model of `[k]P` gives
Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem coreMul384 {half x y : P384.F} (hh : 2 * half = 1) {P : P384.Point} (hP : IsAff P x y) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul P384.n 63 half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  coreMul_of_scheme P384 p384Six 63 (fun _ => ite_eq_left (by decide +kernel : params384.n.testBit 6 = true)) rfl
    (by decide +kernel) hh hP h0 hk

/-- STATUS: P-521, the portable design: for every finite point `P` and `1 ≤ k < n` the field-level model of `[k]P` gives
Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem coreMul521 {half x y : P521.F} (hh : 2 * half = 1) {P : P521.Point} (hP : IsAff P x y) {k : ℕ}
    (h0 : 0 < k) (hk : k < P521.n) :
    ∃ X Y Z, coreMul P521.n 86 half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  coreMul_of_scheme P521 p521Six 86 (fun _ => ite_eq_right (by decide +kernel : ¬ params521.n.testBit 6 = true)) rfl
    (by decide +kernel) hh hP h0 hk

end NistP.Models.Portable
