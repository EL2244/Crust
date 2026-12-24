import NistP.Models.P384Sve.Progs
import NistP.Models.P384Ifma128.Mul
import NistP.Formulas.Frame
import NistP.Formulas.Doubling.DblPairs2m6s
import NistP.Formulas.Addition.MaddTwoLane9m3s
/-!
# P-384 in SVE lanes: `[k]P` on field elements

The table, the digits and the exceptional scalar are those of `Models.P384Ifma128`.  An addition gives the entry less the state, so the
sign of the state turns with every window.
-/
set_option exponentiation.threshold 800
namespace NistP.Models.P384Sve
open NistP.Formulas NistP.Models.P384Ifma128

section Steps
variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- The coordinates alone. -/
def Bare (P : Pt a b) (f n m z : F) : Prop :=
  ∃ x y, IsAff P x y ∧ z * f ≠ 0 ∧ m = 3 * (x * (z * f) ^ 2) ∧ n = -(2 * y * (z * f) ^ 3)

/-- The state of the point `P` at the scale `f`. -/
def St (P : Pt a b) (f : F) (l : List F) : Prop :=
  ∃ n t m Q s z, l = [n, t, m, Q, s, z] ∧ ∃ x y, IsAff P x y ∧ z * f ≠ 0 ∧ m = 3 * (x * (z * f) ^ 2) ∧ n = -(2 * y * (z * f) ^ 3) ∧
    n ^ 2 + Q + 2 * s - t ^ 2 = 2 * (3 * (x * (z * f) ^ 2) ^ 2 + a * (z * f) ^ 4)

/-- An entry `(3 x f^2, 18 y f^3)`. -/
def Entry (P : Pt a b) (f xe ne : F) : Prop := ∃ x y, IsAff P x y ∧ xe = 3 * (x * f ^ 2) ∧ ne = 9 * (2 * y * f ^ 3)

theorem St.bare {P : Pt a b} {f n t m Q s z : F} (h : St P f [n, t, m, Q, s, z]) : Bare P f n m z := by
  obtain ⟨_, _, _, _, _, _, e, x, y, r, h0, h1, h2, -⟩ := h
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨x, y, r, h0, h1, h2⟩

omit [DecidableEq F] in
theorem dbl_eval {n t m Q s z A w : F} (hA : A = t ^ 2 - Q - 2 * s - n ^ 2) (hw : w = 4 * m * n ^ 2 - A ^ 2) :
    dbl.eval [n, t, m, Q, s, z] = [w ^ 2 + A ^ 2 - (w + A) ^ 2 - 8 * n ^ 4, A - (w ^ 2 + A ^ 2 - (w + A) ^ 2 - 8 * n ^ 4), A ^ 2 - 2 * w, A ^ 2, w ^ 2, z * (2 * n)] ∧
      last.eval [n, t, m, Q, s, z] = [w ^ 2 + A ^ 2 - (w + A) ^ 2 - 8 * n ^ 4, A ^ 2 - 2 * w, z * (2 * n)] := by
  have e1 : t * t - Q - 2 * s - n * n = A := by rw [hA]; ring
  have e2 : m * (4 * (n * n)) - A * A = w := by rw [hw]; ring
  constructor <;> simp only [dbl, last, Slp.eval, Slp.runLines, Expr.eval, List.map, List.foldl, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append, Int.cast_ofNat, e1, e2, List.cons.injEq, and_true]
  · refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · refine ⟨by ring, by ring⟩

omit [DecidableEq F] in
theorem add_eval {n m z xe ne h r J D : F} (hh : h = xe * z ^ 2 - m) (hr : r = ne * z ^ 3 - 9 * n) (hJ : J = 12 * h ^ 3) (hD : D = 12 * h ^ 2 * (h + 3 * m) - r ^ 2) :
    add.eval [n, m, z, xe, ne] = [18 * n * J - 2 * r * D, 18 * n * J - 2 * r * D - r, r ^ 2 - J - 2 * D, r ^ 2, D * (D + J), z * (6 * h)] := by
  have e1 : xe * (z * z) - m = h := by rw [hh]; ring
  have e2 : z * z * (ne * z) - 9 * n = r := by rw [hr]; ring
  have e3 : 12 * (h * h) * h = J := by rw [hJ]; ring
  have e4 : 12 * (h * h) * (h + 3 * m) - r * r = D := by rw [hD]; ring
  simp only [add, Slp.eval, Slp.runLines, Expr.eval, List.map, List.foldl, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append, Int.cast_ofNat, e1, e2, e3, e4, List.cons.injEq, and_true, true_and]
  exact ⟨by ring, by ring⟩

theorem dbl_spec (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {f : F} {l : List F} (h : St P f l) (h0 : (2 : ℤ) • P ≠ 0) :
    St ((2 : ℤ) • P) f (dbl.eval l) ∧ ∃ n m z, last.eval l = [n, m, z] ∧ Bare ((2 : ℤ) • P) f n m z := by
  obtain ⟨n, t, m, Q, s, z, rfl, x, y, r, hz, em, en, eL⟩ := h
  obtain ⟨X', N', Z', t', i', e⟩ := dbl_pairs_2m6s.shape (x * (z * f) ^ 2) (-n) (z * f) 0 (n ^ 2 + (n ^ 2 + Q + 2 * s - t ^ 2))
  obtain ⟨x', y', r', hz', e1, e2, e3⟩ := dbl_pairs_2m6s.correct h₂ h₃ ⟨x, y, r, hz, rfl, by rw [en]; ring, by linear_combination eL⟩ e h0
  have r'' : IsAff ((2 : ℤ) • P) x' (-y') := r'.neg.congr (by module)
  refine dbl_pairs_2m6s.lines e fun g tt mu q mm gg D DD c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => ?_
  generalize x * (z * f) ^ 2 = X at *
  have eZ : z * (2 * n) * f = -Z' := by rw [a4]; ring
  obtain ⟨v1, v2⟩ := dbl_eval (n := n) (t := t) (m := m) (Q := Q) (s := s) (z := z) (A := -mu) (w := -D) (by rw [a3, a2, a1]; ring) (by rw [a8, a6, a5, a1, em]; ring)
  have eN : (-D) ^ 2 + (-mu) ^ 2 - (-D + -mu) ^ 2 - 8 * n ^ 4 = -N' := by rw [a11, a10, a9, a7, a6, a1]; ring
  have eX : (-mu) ^ 2 - 2 * -D = 3 * X' := by rw [a14, a8, a6]; ring
  rw [v1, v2, eN, eX]
  have z1 : z * (2 * n) * f ≠ 0 := by rw [eZ]; exact neg_ne_zero.2 hz'
  have z2 : 3 * X' = 3 * (x' * (z * (2 * n) * f) ^ 2) := by rw [eZ, e1]; ring
  have z3 : -N' = -(2 * -y' * (z * (2 * n) * f) ^ 3) := by rw [eZ, e2]; ring
  refine ⟨⟨_, _, _, _, _, _, rfl, x', -y', r'', z1, z2, z3, ?_⟩, _, _, _, rfl, x', -y', r'', z1, z2, z3⟩
  rw [eZ]
  rw [e1, a12, a13, a9, a6] at e3
  linear_combination e3

theorem add_spec (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {R T : Pt a b} {f n m z xe ne : F} (h : Bare R f n m z) (hT : Entry T f xe ne)
    (h0 : R ≠ T) (h1 : R ≠ -T) : St (T - R) f (add.eval [n, m, z, xe, ne]) := by
  obtain ⟨x, y, r, hz, em, en⟩ := h
  obtain ⟨u, v, rT, rfl, rfl⟩ := hT
  obtain ⟨X', N', Z', t', i', e⟩ := madd_two_lane_9m3s.shape (x * (z * f) ^ 2) (-n) (z * f) u (2 * v)
  obtain ⟨x', y', r', hz', e1, e2, e3⟩ := madd_two_lane_9m3s.correct h₂ h₃ ⟨x, y, r, hz, rfl, by rw [en]; ring⟩ ⟨u, v, rT, rfl, rfl⟩ e h0 h1
  refine madd_two_lane_9m3s.lines e fun zz ρ h rr I J W D a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => ?_
  generalize x * (z * f) ^ 2 = X at *
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 * 3 by norm_num]; exact mul_ne_zero h₃ h₃
  rw [add_eval (h := 3 * h) (r := 9 * ρ) (J := 81 * J) (D := 81 * D) (by rw [a3, a1, em]; ring) (by rw [a2, a1]; ring) (by rw [a6, a5]; ring)
    (by rw [a9, a8, a7, a6, a5, a4, em]; ring)]
  have eZ : z * (6 * (3 * h)) * f = 9 * Z' := by rw [a13]; ring
  have eN : 18 * n * (81 * J) - 2 * (9 * ρ) * (81 * D) = -(729 * N') := by rw [a10]; ring
  have eX : (9 * ρ) ^ 2 - 81 * J - 2 * (81 * D) = 243 * X' := by rw [a9, a8, a4]; ring
  refine ⟨_, _, _, _, _, _, rfl, x', y', r', ?_⟩
  rw [eZ, eN, eX]
  refine ⟨mul_ne_zero h9 hz', by rw [e1]; ring, by rw [e2]; ring, ?_⟩
  rw [e1, a11, a12, a4] at e3
  linear_combination 6561 * e3

omit [DecidableEq F] in
theorem start_spec (h₃ : (3 : F) ≠ 0) (ha : a = -3) {T : Pt a b} {f xe ne : F} (hT : Entry T f xe ne) (hf : f ≠ 0) : St T f (start.eval [xe, ne, f, 3]) := by
  obtain ⟨x, y, r, rfl, rfl⟩ := hT
  simp only [start, Slp.eval, Slp.runLines, Expr.eval, List.map, List.foldl, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append]
  refine ⟨_, _, _, _, _, _, rfl, x, y, r, mul_ne_zero h₃ hf, ?_⟩
  push_cast
  refine ⟨by ring, by ring, by rw [ha]; ring⟩

theorem finish_spec (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {R : Pt a b} {f n m z : F} (h : Bare R f n m z) (neg : Bool) :
    ∃ X Y Z, finish.eval [n, m, z, f, if neg then 1 else 0] = [X, Y, Z] ∧ Rep.jac (if neg then R else -R) X Y Z := by
  obtain ⟨x, y, r, hz, rfl, rfl⟩ := h
  have h6 : z * (((6 : ℤ) : F) * f) ≠ 0 := by
    rw [show z * (((6 : ℤ) : F) * f) = 2 * (3 * (z * f)) by push_cast; ring]; exact mul_ne_zero h₂ (mul_ne_zero h₃ hz)
  simp only [finish, Slp.eval, Slp.runLines, Expr.eval, List.map, List.foldl, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append]
  refine ⟨_, _, _, rfl, ?_⟩
  cases neg
  · exact ⟨x, -y, r.neg, h6, by push_cast; ring, by simp only [Bool.false_eq_true, ite_false]; push_cast; ring⟩
  · exact ⟨x, y, r, h6, by push_cast; ring, by simp only [ite_true]; push_cast; ring⟩

end Steps

/-- Five doublings, the last one, and the addition of the entry `xe ne`. -/
def window {F : Type*} [CommRing F] (s : List F) (xe ne : F) : List F := add.eval (last.eval (dbl.eval^[5] s) ++ [xe, ne])

theorem two_ne {R : P384.Point} (h : R ≠ 0) : (2 : ℤ) • R ≠ 0 := by
  rw [ne_eq, P384.zsmul_eq_zero_iff h]; decide +kernel

theorem St.ne {R : P384.Point} {f l} (h : St R f l) : R ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, -, _, _, r, -⟩ := h
  exact r.ne_zero

theorem doubles {R : P384.Point} {f l} (h : St R f l) (j : ℕ) : St ((2 : ℤ) ^ j • R) f (dbl.eval^[j] l) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_smul]
    exact (dbl_spec h₂ h₃ ih (two_ne ih.ne)).1

theorem window_spec {R T : P384.Point} {f xe ne l} (h : St R f l) (hT : Entry T f xe ne) (ok : AddOk (2 ^ 6 • R) T) :
    St (T - 2 ^ 6 • R) f (window l xe ne) := by
  have d := doubles h 5
  obtain ⟨n, m, z, e, r⟩ := (dbl_spec h₂ h₃ d (two_ne d.ne)).2
  rw [show (2 : ℤ) • (2 : ℤ) ^ 5 • R = 2 ^ 6 • R by module] at r
  rw [window, e]
  exact add_spec h₂ h₃ r hT ok.ne ok.ne_neg

/-- The entry for digit `w` of `K`, with the sign turned for even `w`, as halves of those of the table of `Models.P384Ifma128`. -/
def Row (T : List P384.F) (K w : ℕ) (xe ne : P384.F) : Prop :=
  2 * xe = T.getD (2 * digitIndex K w + 1) 0 ∧
    2 * ne = if digitNeg K w ^^ decide (w % 2 = 0) then -T.getD (2 * digitIndex K w) 0 else T.getD (2 * digitIndex K w) 0

/-- The odd multiples of `P` at a common scale, the last element. -/
def Table (P : P384.Point) (T : List P384.F) : Prop :=
  ∀ i : ℕ, i < 32 → Rep.jac ((2 * i + 1 : ℤ) • P) (6 * T.getD (2 * i + 1) 0) (6 * T.getD (2 * i) 0) (6 * T.getD 64 0)

def scaled {F : Type*} [CommRing F] (X Y Z : F) : List F := odd_63_scaled.prog.eval [X, 6 * (X ^ 2 - Z ^ 4), 2 * Y]
/-- The table of a point in Jacobian coordinates. -/
def tableAt {F : Type*} [CommRing F] (X Y Z : F) : List F := (List.range 65).map fun i => if i = 64 then (scaled X Y Z).getD 64 0 * Z else (scaled X Y Z).getD i 0

theorem tableAt_getD {F : Type*} [CommRing F] (X Y Z : F) {i} (h : i < 65) :
    (tableAt X Y Z).getD i 0 = if i = 64 then (scaled X Y Z).getD 64 0 * Z else (scaled X Y Z).getD i 0 := by
  simp [tableAt, List.getD_eq_getElem?_getD, h]

theorem tableAt_spec {X Y Z : P384.F} {P : P384.Point} (hP : Rep.jac P X Y Z) : Table P (tableAt X Y Z) := by
  obtain ⟨x, y, r, hz, rfl, rfl⟩ := hP
  intro i hi
  have nz : ∀ j : ℤ, 0 < j ∧ j < 64 → j • frame hz P ≠ 0 := fun j h e => by
    rw [← map_zsmul, map_eq_zero_iff _ (frame hz).injective] at e
    have := Int.le_of_dvd h.1 ((P384.zsmul_eq_zero_iff r.ne_zero j).1 e)
    have : (64 : ℤ) < P384.n := by decide +kernel
    omega
  have back : ∀ {j : ℤ} {u v f}, Rep.jac (j • frame hz P) u v (6 * f) → Rep.jac (j • P) u v (6 * (f * Z)) := fun ⟨c, d, q, n, e1, e2⟩ => by
    refine ⟨c / Z ^ 2, d / Z ^ 3, (frame_isAff_iff hz).1 ?_, by rw [← mul_assoc]; exact mul_ne_zero n hz, by rw [e1]; field_simp, by rw [e2]; field_simp⟩
    rw [map_zsmul]; convert q using 1 <;> field_simp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ :=
    odd_63_scaled.shape (x * Z ^ 2) (6 * ((x * Z ^ 2) ^ 2 - Z ^ 4)) (2 * (y * Z ^ 3))
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ :=
    odd_63_scaled.correct h₂ h₃ (P := frame hz P) ⟨_, _, (frame_isAff_iff hz).2 r, mul_comm .., by ring⟩ (by ring) e rfl
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
  rw [tableAt_getD _ _ _ (by omega), tableAt_getD _ _ _ (by omega), tableAt_getD _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, scaled, e]
  interval_cases i
  · exact back (j := 1) (by simpa using a0)
  · exact back a1
  · exact back a2
  · exact back a3
  · exact back a4
  · exact back a5
  · exact back a6
  · exact back a7
  · exact back a8
  · exact back a9
  · exact back a10
  · exact back a11
  · exact back a12
  · exact back a13
  · exact back a14
  · exact back a15
  · exact back a16
  · exact back a17
  · exact back a18
  · exact back a19
  · exact back a20
  · exact back a21
  · exact back a22
  · exact back a23
  · exact back a24
  · exact back a25
  · exact back a26
  · exact back a27
  · exact back a28
  · exact back a29
  · exact back a30
  · exact back a31

theorem row_entry {T} {P : P384.Point} (hT : Table P T) {K w : ℕ} {xe ne} (h : Row T K w xe ne) :
    T.getD 64 0 ≠ 0 ∧
      Entry (sgn (decide (w % 2 = 0)) • oddDigit (K + 2 ^ 384) (6 * w) 6 • P) (T.getD 64 0) xe ne := by
  obtain ⟨hi, e⟩ := digit_eq K w
  obtain ⟨x', y', r, hf, e1, e2⟩ := hT _ hi
  obtain ⟨a1, a2⟩ := h
  have h12 : (12 : P384.F) ≠ 0 := num_ne h₂ h₃ 2 1 (by norm_num)
  refine ⟨right_ne_zero_of_mul hf, ?_⟩
  rw [e]
  generalize T.getD 64 0 = f at *
  have ex : xe = 3 * (x' * f ^ 2) := mul_left_cancel₀ h12 (by linear_combination 6 * a1 + e1)
  revert a2
  cases digitNeg K w <;> cases decide (w % 2 = 0) <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> intro a2
  · exact ⟨x', y', r.congr (by simp [sgn]), ex, mul_left_cancel₀ h12 (by linear_combination 6 * a2 + e2)⟩
  · exact ⟨x', -y', r.neg.congr (by simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module), ex, mul_left_cancel₀ h12 (by linear_combination 6 * a2 - e2)⟩
  · exact ⟨x', -y', r.neg.congr (by simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module), ex, mul_left_cancel₀ h12 (by linear_combination 6 * a2 - e2)⟩
  · exact ⟨x', y', r.congr (by simp only [sgn, ite_true]; module), ex, mul_left_cancel₀ h12 (by linear_combination 6 * a2 + e2)⟩

/-- STATUS: P-384, SVE lanes, `[k]P`, as a relation: if the states begin with the entry of the top digit and each is made from
the one before by a window, the last one gives Jacobian coordinates of `k P`, for every point `P` and `1 ≤ k < n`. -/
theorem mul_rel {T} {P : P384.Point} (hP : P ≠ 0) (hT : Table P T) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (xe ne : ℕ → P384.F) (hr : ∀ w < 64, Row T (recode k).1 w (xe w) (ne w)) (st : ℕ → List P384.F)
    (hs : st 0 = start.eval [xe 63, ne 63, T.getD 64 0, 3])
    (hw : ∀ j < 63, st (j + 1) = window (st j) (xe (62 - j)) (ne (62 - j))) {n t m Q s z} (e : st 63 = [n, t, m, Q, s, z]) :
    ∃ X Y Z, finish.eval [n, m, z, T.getD 64 0, if (recode k).2 then 1 else 0] = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have hc : recode k = p384Six.choose k := by
    show _ = avoid _ (badScalar _ 6) _
    rw [badScalar_384.2.2.2.2.1]; rfl
  have hsafe : Safe _ 6 _ _ := p384Six.safe k h0 hk
  have hcong := p384Six.congr k h0 hk
  have hlt : (p384Six.choose k).1 < 2 ^ (378 + 6) := lt_of_le_of_lt hsafe.le p384Six.bound_lt
  rw [← hc] at hsafe hcong hlt
  generalize recode k = r at *
  obtain ⟨K, neg⟩ := r
  dsimp only at *
  have hn := P384.addOrderOf_eq hP
  have key := hsafe.loop hn (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (fun i l A => St (sgn (decide (i % 2 = 0)) • A) (T.getD 64 0) l) (fun i => st (63 - i)) 63
    (fun i hi A h _ ok => by
      obtain ⟨-, h1⟩ := row_entry hT (hr i (by omega))
      rw [oddDigit_add_pow (by omega)] at h1
      have := hw (62 - i) (by omega)
      rw [show 62 - i + 1 = 63 - i by omega, show 62 - (62 - i) = i by omega, show 62 - i = 63 - (i + 1) by omega] at this
      rw [this]
      have q : decide ((i + 1) % 2 = 0) = !decide (i % 2 = 0) := by by_cases c : i % 2 = 0 <;> simp [c] <;> omega
      rw [q] at h
      revert h h1
      cases decide (i % 2 = 0) <;> simp only [sgn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul] <;> intro h h1
      · have := window_spec h h1 (by rw [neg_nsmul]; exact ok.neg_left)
        rwa [neg_nsmul, sub_neg_eq_add, add_comm] at this
      · have := window_spec h h1 ok.neg_right
        rwa [show ∀ u v : P384.Point, -u - v = -(v + u) from fun u v => by abel] at this)
    (by
      obtain ⟨hf, h1⟩ := row_entry hT (hr 63 (by decide))
      rw [show 6 * 63 = 378 from rfl, oddDigit_top hlt (by decide)] at h1
      rw [Nat.sub_self, hs]
      exact start_spec h₃ rfl h1 hf)
  rw [Nat.sub_zero, e] at key
  obtain ⟨X, Y, Z, e', r⟩ := finish_spec h₂ h₃ key.bare neg
  refine ⟨X, Y, Z, e', ?_⟩
  rw [← smul_of_choice hn (x := (K, neg)) hcong]
  cases neg <;> simpa [sgn] using r

end NistP.Models.P384Sve
