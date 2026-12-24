import NistP.Formulas.Part
import NistP.Formulas.Shipped.LanesSlopeEnter
import NistP.Formulas.Shipped.LanesSlopeDouble
import NistP.Formulas.Shipped.LanesPlaneRead
import NistP.Formulas.Shipped.LanesPairSums
import NistP.Formulas.Shipped.LanesPairTables
import NistP.Scalar.WindowGroup
import Mathlib.Tactic.IntervalCases

/-!
# P-384 on four lanes of double-precision floating point: the slope plane and the tables
-/
namespace NistP.Models.P384Avx2
open NistP.Formulas

variable {F : Type*} [Field F] [DecidableEq F] {b : F} (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)

/-- The list is a state `[H, K, S, eta]` of the point. -/
def Plane (P : Pt (-3) b) (s : List F) : Prop :=
  ∃ H K S e k, s = [H, K, S, 6 * e] ∧ Rep.planeEta P (S - K) (K - H) (-S) e k

include h₂ h₃

theorem Plane.enter {P : Pt (-3) b} {x y : F} (h : IsAff P x y) (h2 : (2 : ℤ) • P ≠ 0) (h3 : (3 : ℤ) • P ≠ 0)
    (h4 : (4 : ℤ) • P ≠ 0) : Plane P (lanes_slope_enter.prog.eval [x, y]) := by
  obtain ⟨_, _, _, _, e⟩ := lanes_slope_enter.shape x y
  obtain ⟨r, rfl⟩ := lanes_slope_enter.correct h₂ h₃ ⟨x, y, h, rfl, rfl⟩ e rfl rfl rfl h2 h3 h4
  exact ⟨_, _, _, _, _, e, r⟩

theorem Plane.double {P : Pt (-3) b} {s : List F} (h : Plane P s) (h6 : (6 : ℤ) • P ≠ 0) (h8 : (8 : ℤ) • P ≠ 0) :
    Plane ((-2 : ℤ) • P) (lanes_slope_double.prog.eval s) := by
  obtain ⟨H, K, S, η, k, rfl, r⟩ := h
  obtain ⟨_, _, _, _, e⟩ := lanes_slope_double.shape H K S (6 * η)
  obtain ⟨r, rfl⟩ := lanes_slope_double.correct h₂ h₃ r (by ring) (by ring) rfl e rfl rfl rfl h6 h8
  exact ⟨_, _, _, _, _, e, r⟩

theorem Plane.read {P : Pt (-3) b} {H K S η x y X Y q g : F} (h : Plane P [H, K, S, η])
    (e : lanes_plane_read.prog.eval [H, K, S, η] = [x, y, X, Y, q, g]) :
    ∃ f, Rep.jac P x y f ∧ Rep.jac ((3 : ℤ) • P) X Y f ∧ q = f ^ 4 ∧ g = f ^ 3 := by
  obtain ⟨_, _, _, _, k, e', r⟩ := h
  simp only [List.cons.injEq, and_true] at e'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e'
  exact ⟨_, lanes_plane_read.correct h₂ h₃ r (by ring) (by ring) rfl e rfl⟩

omit h₂ h₃ in
/-- Entry `i` of the table of `A` and `B`. -/
def pairEntry {G : Type*} [AddCommGroup G] (A B : G) (i : ℕ) : G :=
  [B - (3 : ℤ) • A, B - A, B + A, B + (3 : ℤ) • A,
    (3 : ℤ) • B - (3 : ℤ) • A, (3 : ℤ) • B - A, (3 : ℤ) • B + A, (3 : ℤ) • B + (3 : ℤ) • A].getD i 0

/-- STATUS: From states of the slope plane of four pairs of points `A`, `B`, the program `lanes-pair-tables` gives the 32
points `(B or 3 B) ± (A or 3 A)` over one denominator, if none of them is the point at infinity. -/
theorem pair_tables_correct {A B : ℕ → Pt (-3) b} {a c : ℕ → List F} (hA : ∀ j < 4, Plane (A j) (a j))
    (hB : ∀ j < 4, Plane (B j) (c j))
    (ok : ∀ j < 4, AddOk (B j) (A j) ∧ AddOk (B j) ((3 : ℤ) • A j) ∧ AddOk ((3 : ℤ) • B j) (A j) ∧
      AddOk ((3 : ℤ) • B j) ((3 : ℤ) • A j)) {T : List F}
    (hT : T = lanes_pair_tables.prog.eval (a 0 ++ a 1 ++ a 2 ++ a 3 ++ c 0 ++ c 1 ++ c 2 ++ c 3)) :
    ∀ j < 4, ∀ i < 8, Rep.jac (pairEntry (A j) (B j) i) (T.getD (16 * j + 2 * i) 0) (T.getD (16 * j + 2 * i + 1) 0)
      (T.getD 64 0) := by
  have p0 := hA 0 (by decide)
  obtain ⟨_, _, _, _, _, e0, -⟩ := id p0
  rw [e0] at p0 hT
  have p1 := hA 1 (by decide)
  obtain ⟨_, _, _, _, _, e1, -⟩ := id p1
  rw [e1] at p1 hT
  have p2 := hA 2 (by decide)
  obtain ⟨_, _, _, _, _, e2, -⟩ := id p2
  rw [e2] at p2 hT
  have p3 := hA 3 (by decide)
  obtain ⟨_, _, _, _, _, e3, -⟩ := id p3
  rw [e3] at p3 hT
  have p4 := hB 0 (by decide)
  obtain ⟨_, _, _, _, _, e4, -⟩ := id p4
  rw [e4] at p4 hT
  have p5 := hB 1 (by decide)
  obtain ⟨_, _, _, _, _, e5, -⟩ := id p5
  rw [e5] at p5 hT
  have p6 := hB 2 (by decide)
  obtain ⟨_, _, _, _, _, e6, -⟩ := id p6
  rw [e6] at p6 hT
  have p7 := hB 3 (by decide)
  obtain ⟨_, _, _, _, _, e7, -⟩ := id p7
  rw [e7] at p7 hT
  obtain ⟨V, eI, eO, sub⟩ := lanes_pair_tables.prog.exists_vars (inp := a 0 ++ a 1 ++ a 2 ++ a 3 ++ c 0 ++ c 1 ++ c 2 ++ c 3)
    (by rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at eI eO
  have eI : _ = [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7, V 8, V 9, V 10, V 11, V 12, V 13, V 14, V 15, V 16, V 17, V 18, V 19, V 20, V 21, V 22, V 23, V 24, V 25, V 26, V 27, V 28, V 29, V 30, V 31] := eI
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at eI
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31⟩ := eI
  rw [i3, i0, i1, i2] at p0
  obtain ⟨_, a0, b0, c0, d0⟩ := p0.read h₂ h₃ (sub _ (fun j => if j < 4 then 0 + j else 28 + j) [0,1,2,3] [36,37,38,39,40,41]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i7, i4, i5, i6] at p1
  obtain ⟨_, a1, b1, c1, d1⟩ := p1.read h₂ h₃ (sub _ (fun j => if j < 4 then 4 + j else 38 + j) [4,5,6,7] [46,47,48,49,50,51]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i11, i8, i9, i10] at p2
  obtain ⟨_, a2, b2, c2, d2⟩ := p2.read h₂ h₃ (sub _ (fun j => if j < 4 then 8 + j else 48 + j) [8,9,10,11] [56,57,58,59,60,61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i15, i12, i13, i14] at p3
  obtain ⟨_, a3, b3, c3, d3⟩ := p3.read h₂ h₃ (sub _ (fun j => if j < 4 then 12 + j else 58 + j) [12,13,14,15] [66,67,68,69,70,71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i19, i16, i17, i18] at p4
  obtain ⟨_, a4, b4, c4, d4⟩ := p4.read h₂ h₃ (sub _ (fun j => if j < 4 then 16 + j else 68 + j) [16,17,18,19] [76,77,78,79,80,81]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i23, i20, i21, i22] at p5
  obtain ⟨_, a5, b5, c5, d5⟩ := p5.read h₂ h₃ (sub _ (fun j => if j < 4 then 20 + j else 78 + j) [20,21,22,23] [86,87,88,89,90,91]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i27, i24, i25, i26] at p6
  obtain ⟨_, a6, b6, c6, d6⟩ := p6.read h₂ h₃ (sub _ (fun j => if j < 4 then 24 + j else 88 + j) [24,25,26,27] [96,97,98,99,100,101]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [i31, i28, i29, i30] at p7
  obtain ⟨_, a7, b7, c7, d7⟩ := p7.read h₂ h₃ (sub _ (fun j => if j < 4 then 28 + j else 98 + j) [28,29,30,31] [106,107,108,109,110,111]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e := sub lanes_pair_sums.prog (fun j => if j < 48 then 36 + 10 * (j / 6) + j % 6 else 64 + j)
    [36, 37, 38, 39, 40, 41, 46, 47, 48, 49, 50, 51, 56, 57, 58, 59, 60, 61, 66, 67, 68, 69, 70, 71, 76, 77, 78, 79, 80, 81, 86, 87, 88, 89, 90, 91, 96, 97, 98, 99, 100, 101, 106, 107, 108, 109, 110, 111]
    [222, 223, 225, 226, 228, 229, 231, 232, 236, 237, 239, 240, 242, 243, 245, 246, 261, 262, 264, 265, 267, 268, 270, 271, 275, 276, 278, 279, 281, 282, 284, 285, 300, 301, 303, 304, 306, 307, 309, 310, 314, 315, 317, 318, 320, 321, 323, 324, 339, 340, 342, 343, 345, 346, 348, 349, 353, 354, 356, 357, 359, 360, 362, 363, 364]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨o00, o01, o02, o03⟩ := ok 0 (by decide)
  obtain ⟨o10, o11, o12, o13⟩ := ok 1 (by decide)
  obtain ⟨o20, o21, o22, o23⟩ := ok 2 (by decide)
  obtain ⟨o30, o31, o32, o33⟩ := ok 3 (by decide)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ :=
    lanes_pair_sums.correct h₂ h₃ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 d0 c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 c6 d6 c7 d7 e
      o00.ne o00.ne_neg o01.ne o01.ne_neg o02.ne o02.ne_neg o03.ne o03.ne_neg
      o10.ne o10.ne_neg o11.ne o11.ne_neg o12.ne o12.ne_neg o13.ne o13.ne_neg
      o20.ne o20.ne_neg o21.ne o21.ne_neg o22.ne o22.ne_neg o23.ne o23.ne_neg
      o30.ne o30.ne_neg o31.ne o31.ne_neg o32.ne o32.ne_neg o33.ne o33.ne_neg
  rw [hT, eO]
  intro j hj i hi
  interval_cases j <;> interval_cases i
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]

end NistP.Models.P384Avx2
