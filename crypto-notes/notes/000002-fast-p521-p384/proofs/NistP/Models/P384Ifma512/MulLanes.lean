import NistP.Models.P384Ifma512.MulSteps

/-!
# P-384, 512-bit IFMA: the two programs in lanes
-/
namespace NistP.Models.P384Ifma512
open NistP.Formulas

section Field
variable {F : Type} [Field F] [DecidableEq F] {a b : F}
variable (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
variable {n : ℕ} {P : Pt a b} (hP : addOrderOf P = n) (hn : n % 2 = 1)
include h₂ h₃ hP hn

omit hP hn h₂ h₃ [DecidableEq F] in
private theorem eq_map_getD {u : List F} {n : ℕ} (len : u.length = n) : u = (List.range n).map (u.getD · 0) :=
  List.ext_getElem (by simp [len]) fun i h _ => by simp [List.getD_eq_getElem?_getD, h]

/-- What the result `t` of the table program holds. -/
def TableOk (P : Pt a b) (t : List F) : Prop :=
  ∀ i : ℕ, i < 16 → Rep.jac ((2 * i + 1 : ℤ) • P) (t.getD i 0) (t.getD (32 + i) 0) (6 * t.getD 64 0) ∧
    Rep.jac ((32 * (2 * i + 1) : ℤ) • P) (t.getD (16 + i) 0) (t.getD (48 + i) 0) (6 * t.getD 64 0)

/-- STATUS: From an affine point `P` of odd order above 4096 on a curve with `a = -3`, ten doublings and the table
program give the odd multiples `1 .. 31` of `P` and of `32 P` at one scale that is not zero. -/
theorem table_ok (ha : a = -3) (big : 4096 < n) {x y : F} (h : IsAff P x y) :
    TableOk P (odd_multiples_two_tables_lanes.prog.eval (chainIn (rows x y))) := by
  have nz : ∀ c : ℤ, c ≠ 0 → c.natAbs < 4096 → NzMod n c := fun c h1 h2 =>
    nzMod_of_abs_lt h1 (by rw [abs_lt]; omega)
  have ne : ∀ c d : ℤ, c - d ≠ 0 → (c - d).natAbs < 4096 → ¬ c • P = d • P := fun c d h1 h2 e =>
    (nzMod_iff hP _).1 (nz _ h1 h2) (by rw [sub_smul, e, sub_self])
  have s0 : Holds ((1 : ℤ) • P) 1 (rows x y 0) :=
    ⟨x, y, by rwa [one_smul], by simp [rows, first], by simp [rows, first], by simp [rows, first],
      by simp only [rows, first, ha]; ring⟩
  have s1 : Holds _ _ (rows x y 1) := s0.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s2 : Holds _ _ (rows x y 2) := s1.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s3 : Holds _ _ (rows x y 3) := s2.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s4 : Holds _ _ (rows x y 4) := s3.one.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s5 : Holds _ _ (rows x y 5) := s4.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s6 : Holds _ _ (rows x y 6) := s5.one.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s7 : Holds _ _ (rows x y 7) := s6.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s8 : Holds _ _ (rows x y 8) := s7.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s9 : Holds _ _ (rows x y 9) := s8.one.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have s10 : Holds _ _ (rows x y 10) := s9.dbl_mul h₂ h₃ hP hn (nz _ (by decide) (by decide))
  have z3 : (rows x y 3).Z = (rows x y 2).N * (rows x y 2).Z := dbl_Z _
  have z4 : (rows x y 4).Z = (rows x y 3).N * 1 := dbl_Z _
  have z5 : (rows x y 5).Z = (rows x y 4).N * (rows x y 4).Z := dbl_Z _
  have z8 : (rows x y 8).Z = (rows x y 7).N * (rows x y 7).Z := dbl_Z _
  have z9 : (rows x y 9).Z = (rows x y 8).N * 1 := dbl_Z _
  have z10 : (rows x y 10).Z = (rows x y 9).N * (rows x y 9).Z := dbl_Z _
  have a0 := s0.triple (z := 1) (by simp [rows, first])
  generalize rows x y = r at *
  have pos : ∀ {c d : ℤ} {f s}, Holds (c • P) f s → c = d → Holds (d • P) f s := fun h e => e ▸ h
  have neg : ∀ {c d : ℤ} {f s}, Holds (c • P) f s → c = -d → Holds (-(d • P)) f s :=
    fun h e => by rw [← neg_smul, ← e]; exact h
  obtain ⟨u, hu⟩ : ∃ u, u = odd_multiples_two_tables_lanes.prog.eval
      [(r 0).T, (r 2).T, (r 3).T, (r 4).T, (r 5).T, (r 7).T, (r 8).T, (r 9).T,
       (r 0).N, (r 2).N, -(r 3).N, (r 4).N, -(r 5).N, -(r 7).N, (r 8).N, -(r 9).N, (r 3).Z, (r 2).N ^ 2, (r 4).N,
       (r 5).Z, (r 8).Z, (r 7).N ^ 2, (r 9).N, (r 10).Z, 12 * (r 10).T, 12 * (r 10).N] := ⟨_, rfl⟩
  have e : _ = [u.getD 0 0, u.getD 1 0, u.getD 2 0, u.getD 3 0, u.getD 4 0, u.getD 5 0, u.getD 6 0, u.getD 7 0, u.getD 8 0,
      u.getD 9 0, u.getD 10 0, u.getD 11 0, u.getD 12 0, u.getD 13 0, u.getD 14 0, u.getD 15 0, u.getD 16 0, u.getD 17 0,
      u.getD 18 0, u.getD 19 0, u.getD 20 0, u.getD 21 0, u.getD 22 0, u.getD 23 0, u.getD 24 0, u.getD 25 0, u.getD 26 0,
      u.getD 27 0, u.getD 28 0, u.getD 29 0, u.getD 30 0, u.getD 31 0, u.getD 32 0, u.getD 33 0, u.getD 34 0, u.getD 35 0,
      u.getD 36 0, u.getD 37 0, u.getD 38 0, u.getD 39 0, u.getD 40 0, u.getD 41 0, u.getD 42 0, u.getD 43 0, u.getD 44 0,
      u.getD 45 0, u.getD 46 0, u.getD 47 0, u.getD 48 0, u.getD 49 0, u.getD 50 0, u.getD 51 0, u.getD 52 0, u.getD 53 0,
      u.getD 54 0, u.getD 55 0, u.getD 56 0, u.getD 57 0, u.getD 58 0, u.getD 59 0, u.getD 60 0, u.getD 61 0, u.getD 62 0,
      u.getD 63 0, u.getD 64 0] :=
    hu.symm.trans ((eq_map_getD (n := 65) (by rw [hu, Slp.eval, List.length_map]; rfl)).trans rfl)
  have := odd_multiples_two_tables_lanes.correct h₂ h₃ (z := (r 2).Z) (w := (r 7).Z) a0
    ((pos s2 (d := 4) (by decide)).triple (by ring)) ((neg s3 (d := 8) (by decide)).triple_neg (by ring))
    ((pos s4 (d := 16) (by decide)).triple (by rw [z4]; ring))
    ((neg s5 (d := 32) (by decide)).triple_neg (by ring)) ((neg s7 (d := 128) (by decide)).triple_neg (by ring))
    ((pos s8 (d := 256) (by decide)).triple (by ring))
    ((neg s9 (d := 512) (by decide)).triple_neg (by rw [z9]; ring))
    ((pos s10 (d := 1024) (by decide)).triple (by ring))
    rfl rfl
    (by rw [z3]; ring) rfl rfl (by rw [z5, z4]; ring) (by rw [z8]; ring) (by ring) (by ring)
    (by rw [z10, z9]; ring) e
  simp only [ne_eq, ← neg_smul, ← sub_smul, ← add_smul] at this
  have := this 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) (ne _ _ (by decide) (by decide)) 
    (ne _ _ (by decide) (by decide))
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩ := this
  unfold chainIn
  rw [e]
  intro i hi
  interval_cases i
  · exact ⟨p0, q0⟩
  · exact ⟨p1, q1⟩
  · exact ⟨p2, q2⟩
  · exact ⟨p3, q3⟩
  · exact ⟨p4, q4⟩
  · exact ⟨p5, q5⟩
  · exact ⟨p6, q6⟩
  · exact ⟨p7, q7⟩
  · exact ⟨p8, q8⟩
  · exact ⟨p9, q9⟩
  · exact ⟨p10, q10⟩
  · exact ⟨p11, q11⟩
  · exact ⟨p12, q12⟩
  · exact ⟨p13, q13⟩
  · exact ⟨p14, q14⟩
  · exact ⟨p15, q15⟩

omit hP hn h₂ h₃ in
/-- What the result `u` of the program for the slopes holds; `m` is the product of the differences. -/
theorem slopes_ok (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (xl xh yl yh : ℕ → F) (fq : F) (h : ∀ w < 38, xh w - xl w ≠ 0) {u : List F}
    (hu : u = slopes_38_sums_lanes.prog.eval ((List.range 38).flatMap (fun w => [xl w, xh w, yl w, yh w]) ++ [fq])) :
    ∃ m, m ≠ 0 ∧ u.getD 38 0 = 3 * m ^ 2 ∧ u.getD 39 0 = 18 * m ^ 3 ∧ u.getD 40 0 = fq * m ∧
      u.getD 41 0 = u.getD 40 0 ^ 2 ∧ ∀ w < 38, u.getD w 0 * (xh w - xl w) = m * (yh w - yl w) := by
  have len : u.length = 80 := by rw [hu, Slp.eval, List.length_map]; rfl
  have e : slopes_38_sums_lanes.prog.eval [xl 0, xh 0, yl 0, yh 0, xl 1, xh 1, yl 1, yh 1, xl 2, xh 2, yl 2, yh 2, xl 3, xh 3, yl 3, yh 3,
      xl 4, xh 4, yl 4, yh 4, xl 5, xh 5, yl 5, yh 5, xl 6, xh 6, yl 6, yh 6, xl 7, xh 7, yl 7, yh 7,
      xl 8, xh 8, yl 8, yh 8, xl 9, xh 9, yl 9, yh 9, xl 10, xh 10, yl 10, yh 10, xl 11, xh 11, yl 11, yh 11,
      xl 12, xh 12, yl 12, yh 12, xl 13, xh 13, yl 13, yh 13, xl 14, xh 14, yl 14, yh 14, xl 15, xh 15, yl 15, yh 15,
      xl 16, xh 16, yl 16, yh 16, xl 17, xh 17, yl 17, yh 17, xl 18, xh 18, yl 18, yh 18, xl 19, xh 19, yl 19, yh 19,
      xl 20, xh 20, yl 20, yh 20, xl 21, xh 21, yl 21, yh 21, xl 22, xh 22, yl 22, yh 22, xl 23, xh 23, yl 23, yh 23,
      xl 24, xh 24, yl 24, yh 24, xl 25, xh 25, yl 25, yh 25, xl 26, xh 26, yl 26, yh 26, xl 27, xh 27, yl 27, yh 27,
      xl 28, xh 28, yl 28, yh 28, xl 29, xh 29, yl 29, yh 29, xl 30, xh 30, yl 30, yh 30, xl 31, xh 31, yl 31, yh 31,
      xl 32, xh 32, yl 32, yh 32, xl 33, xh 33, yl 33, yh 33, xl 34, xh 34, yl 34, yh 34, xl 35, xh 35, yl 35, yh 35,
      xl 36, xh 36, yl 36, yh 36, xl 37, xh 37, yl 37, yh 37, fq] =
      [u.getD 0 0, u.getD 1 0, u.getD 2 0, u.getD 3 0, u.getD 4 0, u.getD 5 0, u.getD 6 0, u.getD 7 0, u.getD 8 0,
      u.getD 9 0, u.getD 10 0, u.getD 11 0, u.getD 12 0, u.getD 13 0, u.getD 14 0, u.getD 15 0, u.getD 16 0, u.getD 17 0,
      u.getD 18 0, u.getD 19 0, u.getD 20 0, u.getD 21 0, u.getD 22 0, u.getD 23 0, u.getD 24 0, u.getD 25 0, u.getD 26 0,
      u.getD 27 0, u.getD 28 0, u.getD 29 0, u.getD 30 0, u.getD 31 0, u.getD 32 0, u.getD 33 0, u.getD 34 0, u.getD 35 0,
      u.getD 36 0, u.getD 37 0, u.getD 38 0, u.getD 39 0, u.getD 40 0, u.getD 41 0, u.getD 42 0, u.getD 43 0, u.getD 44 0,
      u.getD 45 0, u.getD 46 0, u.getD 47 0, u.getD 48 0, u.getD 49 0, u.getD 50 0, u.getD 51 0, u.getD 52 0, u.getD 53 0,
      u.getD 54 0, u.getD 55 0, u.getD 56 0, u.getD 57 0, u.getD 58 0, u.getD 59 0, u.getD 60 0, u.getD 61 0, u.getD 62 0,
      u.getD 63 0, u.getD 64 0, u.getD 65 0, u.getD 66 0, u.getD 67 0, u.getD 68 0, u.getD 69 0, u.getD 70 0, u.getD 71 0,
      u.getD 72 0, u.getD 73 0, u.getD 74 0, u.getD 75 0, u.getD 76 0, u.getD 77 0, u.getD 78 0, u.getD 79 0] := by
    exact hu.symm.trans ((eq_map_getD len).trans rfl)
  obtain ⟨c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37⟩ :=
    slopes_38_sums_lanes.correct (a := 0) (b := 0) h₂ h₃ 
      (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)) 
      (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide)) (h 9 (by decide)) 
      (h 10 (by decide)) (h 11 (by decide)) (h 12 (by decide)) (h 13 (by decide)) (h 14 (by decide)) 
      (h 15 (by decide)) (h 16 (by decide)) (h 17 (by decide)) (h 18 (by decide)) (h 19 (by decide)) 
      (h 20 (by decide)) (h 21 (by decide)) (h 22 (by decide)) (h 23 (by decide)) (h 24 (by decide)) 
      (h 25 (by decide)) (h 26 (by decide)) (h 27 (by decide)) (h 28 (by decide)) (h 29 (by decide)) 
      (h 30 (by decide)) (h 31 (by decide)) (h 32 (by decide)) (h 33 (by decide)) (h 34 (by decide)) 
      (h 35 (by decide)) (h 36 (by decide)) (h 37 (by decide)) e rfl
  refine ⟨_, c0, c1, c2, c3, c4, fun w hw => ?_⟩
  interval_cases w
  · exact d0
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact d8
  · exact d9
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d14
  · exact d15
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d24
  · exact d25
  · exact d26
  · exact d27
  · exact d28
  · exact d29
  · exact d30
  · exact d31
  · exact d32
  · exact d33
  · exact d34
  · exact d35
  · exact d36
  · exact d37

end Field
end NistP.Models.P384Ifma512
