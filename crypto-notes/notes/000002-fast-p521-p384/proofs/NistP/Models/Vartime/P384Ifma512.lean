import NistP.Models.Vartime.P384Ifma512Model
import NistP.Models.P384Ifma512.MulSteps
import NistP.Models.Common.Chars
import NistP.Models.Common.Words
import NistP.Scalar.Comb

/-!
# P-384, IFMA-512 design, variable time: the sums are exact if `Z ≠ 0`
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma512
open NistP.Formulas NistP.Models.P384Ifma512

local notation "Stands" => NistP.Models.P384Ifma512.Holds

private theorem small {Q : P384.Point} (h : Q ≠ 0) (m : ℤ) (hm : 0 < m ∧ m < 100 := by decide) : m • Q ≠ 0 :=
  P384.small_smul_ne h hm.1 (hm.2.trans (by norm_num))

private theorem holds_ne {A : P384.Point} {f : P384.F} {s : St P384.F} (h : Stands A f s) : A ≠ 0 :=
  h.choose_spec.choose_spec.1.ne_zero

private theorem dbl_ok {A : P384.Point} {f : P384.F} {s : St P384.F} (h : Stands A f s) :
    Stands ((-2 : ℤ) • A) f (dbl s) := h.dbl two_ne384 three_ne384 (small (holds_ne h) 2)

private theorem dbls_ok {A : P384.Point} {f : P384.F} {s : St P384.F} (h : Stands A f s) (n : ℕ) :
    Stands ((-2 : ℤ) ^ n • A) f (dbl^[n] s) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', mul_smul]; exact dbl_ok ih

private theorem st_congr {A B : P384.Point} {f : P384.F} {s : St P384.F} (h : Stands A f s) (e : A = B) :
    Stands B f s := e ▸ h

private theorem jac_congr {A B : P384.Point} {X Y Z : P384.F} (h : Rep.jac A X Y Z) (e : A = B) : Rep.jac B X Y Z :=
  e ▸ h

theorem first_ok {P : P384.Point} {x y : P384.F} (h : IsAff P x y) : Stands P 1 (first x y) :=
  ⟨x, y, h, by simp [first], by simp [first], by simp [first], by simp only [first]; ring⟩

/-- What the tables need of a chain: 1, 4, 8 times the point over `f` and 16, 64, 128 times it over `f Z₄`. -/
private theorem chain_ok {A : P384.Point} {f : P384.F} {s : St P384.F} (h : Stands A f s) (hZ : s.Z = 1) :
    let p := chain s
    (Rep.jacTriple A (p 0).T (p 0).N f ∧ Rep.jacTriple ((4 : ℤ) • A) (p 2).T (p 2).N (f * (p 2).Z) ∧
      Rep.jacTriple ((8 : ℤ) • A) (p 3).T (-(p 3).N) (f * (p 3).Z)) ∧
    (Rep.jacTriple ((16 : ℤ) • A) (p 4).T (p 4).N (f * (p 4).Z) ∧
      Rep.jacTriple ((4 : ℤ) • (16 : ℤ) • A) (p 6).T (p 6).N (f * (p 4).Z * (p 6).Z) ∧
      Rep.jacTriple ((8 : ℤ) • (16 : ℤ) • A) (p 7).T (-(p 7).N) (f * (p 4).Z * (p 7).Z)) ∧
    Stands ((-128 : ℤ) • A) ((p 4).Z * f) (p 7) := by
  have h2 : Stands ((4 : ℤ) • A) f (chain s 2) := st_congr (dbl_ok (dbl_ok h)) (by module)
  have h3 : Stands (-((8 : ℤ) • A)) f (chain s 3) := st_congr (dbl_ok h2) (by module)
  have h4 : Stands ((16 : ℤ) • A) f (chain s 4) := st_congr (dbl_ok h3) (by module)
  have h6 : Stands ((4 : ℤ) • (16 : ℤ) • A) ((chain s 4).Z * f) (chain s 6) :=
    st_congr (dbl_ok (dbl_ok h4.one)) (by module)
  have h7 : Stands (-((8 : ℤ) • (16 : ℤ) • A)) ((chain s 4).Z * f) (chain s 7) := st_congr (dbl_ok h6) (by module)
  exact ⟨⟨h.triple (by rw [hZ, one_mul]), h2.triple (by ring), h3.triple_neg (by ring)⟩,
    ⟨h4.triple (by ring), h6.triple (by ring), h7.triple_neg (by ring)⟩, st_congr (h7) (by module)⟩

/-- The list holds the odd multiples up to 15 of the points `B 0 .. B 3`. -/
def TablesOk (B : ℕ → P384.Point) (T : List P384.F) : Prop :=
  ∀ t < 4, ∀ i : ℕ, i < 8 → Rep.jac ((2 * (i : ℤ) + 1) • B t) (T.getD (16 * t + 2 * i) 0)
    (T.getD (16 * t + 2 * i + 1) 0) (6 * T.getD 64 0)

/-- The six points whose multiples a column adds. -/
noncomputable def bases (P Q : P384.Point) : ℕ → P384.Point
  | 0 => P
  | 1 => (16 : ℤ) • P
  | 2 => Q
  | 3 => (16 : ℤ) • Q
  | 4 => P384.G
  | _ => (2 : ℤ) ^ 192 • P384.G

private theorem ten {J : P384.Point} (h : J ≠ 0) :
    (4 : ℤ) • J ≠ J ∧ (4 : ℤ) • J ≠ -J ∧ (8 : ℤ) • J ≠ J ∧ (8 : ℤ) • J ≠ -J ∧ (8 : ℤ) • J ≠ (4 : ℤ) • J - J ∧
      (8 : ℤ) • J ≠ -((4 : ℤ) • J) + J ∧ (8 : ℤ) • J ≠ (4 : ℤ) • J + J ∧ (8 : ℤ) • J ≠ -((4 : ℤ) • J) - J ∧
      (2 : ℤ) • (8 : ℤ) • J ≠ J ∧ (2 : ℤ) • J ≠ 0 :=
  have ap : ∀ (u : ℤ) {X Y : P384.Point}, X - Y = u • J → 0 < u ∧ u < 100 → X ≠ Y :=
    fun u X Y e hu e' => small h u hu (by rw [← e, e', sub_self])
  ⟨ap 3 (by module) (by decide), ap 5 (by module) (by decide), ap 7 (by module) (by decide),
    ap 9 (by module) (by decide), ap 5 (by module) (by decide), ap 11 (by module) (by decide),
    ap 3 (by module) (by decide), ap 13 (by module) (by decide), ap 15 (by module) (by decide), small h 2⟩

theorem tables_ok {P Q : P384.Point} {f : P384.F} {p q : St P384.F} (hp : Stands P 1 p) (hq : Stands Q f q)
    (zp : p.Z = 1) (zq : q.Z = 1) : TablesOk (bases P Q) (tables (chain p) (chain q) f) := by
  obtain ⟨⟨a₀, a₁, a₂⟩, ⟨b₀, b₁, b₂⟩, -⟩ := chain_ok hp zp
  obtain ⟨⟨c₀, c₁, c₂⟩, ⟨d₀, d₁, d₂⟩, -⟩ := chain_ok hq zq
  rw [one_mul] at b₀ b₁ b₂
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := ten (holds_ne hp)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ten (small (holds_ne hp) 16)
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := ten (holds_ne hq)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := ten (small (holds_ne hq) 16)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ :=
    odd_15_four_points_lanes.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have := odd_15_four_points_lanes.correct two_ne384 three_ne384 a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ e
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := this
  intro t ht i hi
  rw [tables, e]
  interval_cases t <;> interval_cases i
  · exact jac_congr h0 (show _ = (1 : ℤ) • P by module)
  · exact jac_congr h1 (show _ = (3 : ℤ) • P by module)
  · exact jac_congr h2 (show _ = (5 : ℤ) • P by module)
  · exact jac_congr h3 (show _ = (7 : ℤ) • P by module)
  · exact jac_congr h4 (show _ = (9 : ℤ) • P by module)
  · exact jac_congr h5 (show _ = (11 : ℤ) • P by module)
  · exact jac_congr h6 (show _ = (13 : ℤ) • P by module)
  · exact jac_congr h7 (show _ = (15 : ℤ) • P by module)
  · exact jac_congr h8 (show _ = (1 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h9 (show _ = (3 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h10 (show _ = (5 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h11 (show _ = (7 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h12 (show _ = (9 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h13 (show _ = (11 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h14 (show _ = (13 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h15 (show _ = (15 : ℤ) • (16 : ℤ) • P by module)
  · exact jac_congr h16 (show _ = (1 : ℤ) • Q by module)
  · exact jac_congr h17 (show _ = (3 : ℤ) • Q by module)
  · exact jac_congr h18 (show _ = (5 : ℤ) • Q by module)
  · exact jac_congr h19 (show _ = (7 : ℤ) • Q by module)
  · exact jac_congr h20 (show _ = (9 : ℤ) • Q by module)
  · exact jac_congr h21 (show _ = (11 : ℤ) • Q by module)
  · exact jac_congr h22 (show _ = (13 : ℤ) • Q by module)
  · exact jac_congr h23 (show _ = (15 : ℤ) • Q by module)
  · exact jac_congr h24 (show _ = (1 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h25 (show _ = (3 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h26 (show _ = (5 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h27 (show _ = (7 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h28 (show _ = (9 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h29 (show _ = (11 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h30 (show _ = (13 : ℤ) • (16 : ℤ) • Q by module)
  · exact jac_congr h31 (show _ = (15 : ℤ) • (16 : ℤ) • Q by module)

/-- The constant tables hold 128 odd multiples of `G` and of `2 ^ 192 G`. -/
def Constants (g : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ s < 2, ∀ i : ℕ, i < 128 → IsAff ((2 * (i : ℤ) + 1) • bases 0 0 (s + 4)) (g s i).1 (g s i).2

/-- The digit of table `t` in column `c`, with the sign of its term. -/
def Digits.digit (d : Digits) (t c : ℕ) : ℤ := sgn (d.sign (t / 2)) * (2 * d.value t c + 1 - 2 * half t)

private theorem value_lt (d : Digits) (t c : ℕ) : d.value t c < 2 * half t := by
  unfold Digits.value half byte; split_ifs <;> omega

private theorem digit_index (d : Digits) (t c : ℕ) : d.index t c < half t ∧
    sgn (d.minus t c) * (2 * (d.index t c : ℤ) + 1) = sgn (flip c) * d.digit t c := by
  have := value_lt d t c
  rw [Digits.minus, sgn_xor, sgn_xor, Digits.digit, Digits.index]
  by_cases h : d.value t c < half t
  · rw [ite_eq_right (by omega), decide_eq_true h, show sgn true = -1 from rfl,
      show ((half t - 1 - d.value t c : ℕ) : ℤ) = half t - 1 - d.value t c by omega]
    exact ⟨by omega, by ring⟩
  · rw [ite_eq_left (by omega), decide_eq_false h, show sgn false = 1 from rfl,
      show ((d.value t c - half t : ℕ) : ℤ) = d.value t c - half t by omega]
    exact ⟨by omega, by ring⟩

variable {P Q : P384.Point} {T : List P384.F} {g : ℕ → ℕ → P384.F × P384.F} {d : Digits}

/-- The point of table `t` in column `c`. -/
noncomputable def term (P Q : P384.Point) (d : Digits) (t c : ℕ) : P384.Point :=
  (sgn (flip c) * d.digit t c) • bases P Q t

private theorem point_low (hT : TablesOk (bases P Q) T) {t : ℕ} (ht : t < 4) (c : ℕ) :
    Rep.jac (term P Q d t c) (point T g d t c).1 (point T g d t c).2 (6 * T.getD 64 0) := by
  obtain ⟨lt, e⟩ := digit_index d t c
  obtain ⟨x, y, a, hz, ex, ey⟩ := hT t ht _ (by simpa [half, ht] using lt)
  rw [term, ← e, mul_smul, point, ite_eq_left ht]
  cases d.minus t c
  · exact ⟨x, y, by simpa [sgn] using a, hz, ex, ey⟩
  · exact ⟨x, -y, by simpa [sgn, -neg_add_rev] using a.neg, hz, ex, by simp only [cneg, ite_true]; rw [ey]; ring⟩

private theorem point_high (hg : Constants g) {t : ℕ} (ht : 4 ≤ t) (ht' : t < 6) (c : ℕ) :
    Rep.aff (term P Q d t c) (point T g d t c).1 (point T g d t c).2 := by
  obtain ⟨lt, e⟩ := digit_index d t c
  have a := hg (t - 4) (by omega) _ (by simpa [half, not_lt.2 ht] using lt)
  rw [show bases 0 0 (t - 4 + 4) = bases P Q t by interval_cases t <;> rfl] at a
  rw [term, ← e, mul_smul, point, ite_eq_right (by omega)]
  cases d.minus t c
  · exact ⟨_, _, a.congr (by simp [sgn]), rfl, rfl⟩
  · exact ⟨_, _, a.neg.congr (by simp only [sgn, ite_true]; module), rfl, rfl⟩

/-- The sum of column `c`. -/
noncomputable def columnSum (P Q : P384.Point) (d : Digits) (c : ℕ) : P384.Point :=
  term P Q d 0 c + term P Q d 1 c + term P Q d 2 c + term P Q d 3 c + (term P Q d 4 c + term P Q d 5 c)

private theorem mul_others (g : ℕ → P384.F) {l : ℕ} (hl : l < 8) : g l * others g l = all g := by
  interval_cases l <;>
    simp only [others, all, four, two, Nat.reduceXor, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub] <;> ring

private theorem apart {A B : P384.Point} {x₁ n₁ x₂ n₂ f : P384.F} (h₁ : Rep.jacN A x₁ n₁ f) (h₂ : Rep.jacN B x₂ n₂ f)
    (h : x₁ - x₂ ≠ 0) : A ≠ B ∧ A ≠ -B :=
  have := (Over.sub_ne_zero_iff h₁.over.2 h₁.over.1 h₂.over.1).1 h
  ⟨sub_ne_zero.1 this.1, fun e => this.2 (by rw [e, neg_add_cancel])⟩

theorem column_ok (hT : TablesOk (bases P Q) T) (hg : Constants g)
    (hs : all (fun l => (front T g d l).getD 13 0) ≠ 0) {c : ℕ} (hc : c < 24) :
    Rep.jacTriple18 (columnSum P Q d c) (column (front T g d) c).1 (column (front T g d) c).2
      (4 * all fun l => (front T g d l).getD 13 0) := by
  obtain ⟨k, l, hk, hl, rfl⟩ : ∃ k l, k < 3 ∧ l < 8 ∧ c = 8 * k + l := ⟨c / 8, c % 8, by omega, by omega, by omega⟩
  have em := mul_others (fun l => (front T g d l).getD 13 0) hl
  rw [column, show (8 * k + l) % 8 = l by omega, show (8 * k + l) / 8 = k by omega, ← em]
  rw [← em] at hs
  generalize others (fun l => (front T g d l).getD 13 0) l = o at *
  obtain ⟨xA0, nA0, xB0, nB0, xA1, nA1, xB1, nB1, xA2, nA2, xB2, nB2, c, z, e⟩ :=
    three_columns_to_pairs.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have ef : front T g d l = _ := e
  simp only [ef] at hs ⊢
  replace hs : z * o ≠ 0 := hs
  have hc : c ≠ 0 := fun h => by
    obtain ⟨u, hu⟩ : ∃ u, z = c * u := three_columns_to_pairs.lines e (by intros; exact ⟨_, by assumption⟩)
    exact hs (by rw [hu, h, zero_mul, zero_mul])
  have lo := fun t ht c => point_low (g := g) (d := d) hT (t := t) ht c
  have hi := fun t ht ht' c => point_high (P := P) (Q := Q) (T := T) (d := d) hg (t := t) ht ht' c
  have nx := mt (three_columns_to_pairs.case1 two_ne384 three_ne384
    (lo 0 (by omega) l) (lo 1 (by omega) l) (lo 2 (by omega) l) (lo 3 (by omega) l)
    (hi 4 (by omega) (by omega) l) (hi 5 (by omega) (by omega) l)
    (lo 0 (by omega) (8 + l)) (lo 1 (by omega) (8 + l)) (lo 2 (by omega) (8 + l)) (lo 3 (by omega) (8 + l))
    (hi 4 (by omega) (by omega) (8 + l)) (hi 5 (by omega) (by omega) (8 + l))
    (lo 0 (by omega) (16 + l)) (lo 1 (by omega) (16 + l)) (lo 2 (by omega) (16 + l)) (lo 3 (by omega) (16 + l))
    (hi 4 (by omega) (by omega) (16 + l)) (hi 5 (by omega) (by omega) (16 + l)) e) hc
  simp only [not_or] at nx
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23⟩ := nx
  obtain ⟨a0, b0, a1, b1, a2, b2, rfl⟩ := three_columns_to_pairs.correct two_ne384 three_ne384
    (lo 0 (by omega) l) (lo 1 (by omega) l) (lo 2 (by omega) l) (lo 3 (by omega) l)
    (hi 4 (by omega) (by omega) l) (hi 5 (by omega) (by omega) l)
    (lo 0 (by omega) (8 + l)) (lo 1 (by omega) (8 + l)) (lo 2 (by omega) (8 + l)) (lo 3 (by omega) (8 + l))
    (hi 4 (by omega) (by omega) (8 + l)) (hi 5 (by omega) (by omega) (8 + l))
    (lo 0 (by omega) (16 + l)) (lo 1 (by omega) (16 + l)) (lo 2 (by omega) (16 + l)) (lo 3 (by omega) (16 + l))
    (hi 4 (by omega) (by omega) (16 + l)) (hi 5 (by omega) (by omega) (16 + l)) e
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have d0 := apart a0 b0 (left_ne_zero_of_mul (left_ne_zero_of_mul hd))
  have d1 := apart a1 b1 (right_ne_zero_of_mul (left_ne_zero_of_mul hd))
  have d2 := apart a2 b2 (right_ne_zero_of_mul hd)
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, e'⟩ := three_pairs_foreign.shape xA0 nA0 xB0 nB0 xA1 nA1 xB1 nB1 xA2 nA2 xB2 nB2 o
  obtain ⟨r0, r1, r2⟩ := three_pairs_foreign.correct two_ne384 three_ne384 a0 b0 a1 b1 a2 b2
    (right_ne_zero_of_mul hs) e' d0.1 d0.2 d1.1 d1.2 d2.1 d2.2
  erw [e']
  change Rep.jacTriple18 _ _ _ (4 * (c * _ * o))
  rw [← mul_assoc, ← mul_assoc]
  interval_cases k
  · rw [Nat.mul_zero, Nat.zero_add]; exact r0
  · exact r1
  · exact r2

private theorem add_Z (s : St P384.F) (e : P384.F × P384.F) : (add s e).Z = 6 * s.Z * (e.1 * s.Z ^ 2 - s.T) := by
  obtain ⟨T, N, Z, D, S, l, h⟩ := madd_line_tripled_8m3s.shape s.T s.N s.Z e.1 e.2
  simp only [add, h]
  change Z = _
  exact madd_line_tripled_8m3s.lines h (by intros; subst_vars; ring)

private theorem dbls_Z {s : St P384.F} (n : ℕ) (h : (dbl^[n] s).Z ≠ 0) : s.Z ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', dbl_Z] at h; exact ih (right_ne_zero_of_mul h)

private theorem add_ok {A E : P384.Point} {f : P384.F} {s : St P384.F} {e : P384.F × P384.F} (h : Stands A f s)
    (hE : Rep.jacTriple18 E e.1 e.2 f) (hz : (add s e).Z ≠ 0) : Stands (-(A + E)) f (add s e) := by
  refine h.add two_ne384 three_ne384 hE ?_
  obtain ⟨x, y, a, -, ex, -⟩ := h
  obtain ⟨x', y', a', -, ex', -⟩ := hE
  have : x ≠ x' := fun e => hz (by rw [add_Z, ex, ex', e]; ring)
  exact ⟨a.ne_zero, a'.ne_zero, fun e => this (a.unique (e ▸ a')).1, fun e => this (a.unique (e ▸ a'.neg)).1⟩

/-- The value of the digits from column `c` up. -/
def upper (s c : ℕ) : ℤ := 2 * (s / 256 ^ c : ℕ) + 1 - 256 ^ (24 - c)

private theorem upper_step (s : ℕ) {c : ℕ} (hc : c < 24) :
    upper s c = 256 * upper s (c + 1) + (2 * byte s c - 255) := by
  have : s / 256 ^ c = 256 * (s / 256 ^ (c + 1)) + byte s c := by
    rw [byte, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  rw [upper, upper, this, show 24 - c = 24 - (c + 1) + 1 by omega, pow_succ]
  push_cast; ring

/-- The sum of the columns from `c` up. -/
noncomputable def total (P Q : P384.Point) (d : Digits) (c : ℕ) : P384.Point :=
  (sgn (d.sign 0) * upper (d.bits 0) c) • P + (sgn (d.sign 1) * upper (d.bits 1) c) • Q +
    (sgn (d.sign 2) * (upper (d.bits 2) c + upper (d.bits 3) c * 2 ^ 192)) • P384.G

private theorem total_step {c : ℕ} (hc : c < 24) :
    sgn (flip c) • total P Q d c = (256 : ℤ) • sgn (flip c) • total P Q d (c + 1) + columnSum P Q d c := by
  have lo : ∀ i < 2, (d.value (2 * i) c : ℤ) + 16 * d.value (2 * i + 1) c = byte (d.bits i) c := fun i hi => by
    interval_cases i <;> simp [Digits.value] <;> omega
  have h₀ := lo 0 (by omega)
  have h₁ := lo 1 (by omega)
  simp only [total, upper_step _ hc, ← h₀, ← h₁]
  change _ = _ + (_ • P + _ • (16 : ℤ) • P + _ • Q + _ • (16 : ℤ) • Q + (_ • P384.G + _ • (2 : ℤ) ^ 192 • P384.G))
  generalize (2 : ℤ) ^ 192 = w
  simp only [Digits.digit, half, Nat.reduceLT, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false,
    Nat.lt_irrefl, Nat.cast_ofNat, show d.value 4 c = byte (d.bits 2) c from rfl,
    show d.value 5 c = byte (d.bits 3) c from rfl]
  module

/-- STATUS: P-384, IFMA-512 design, variable time: if the tables are right, the columns and Horner's rule give `Z = 0` or
Jacobian coordinates of the sum that the digits name, for four numbers of 192 bits. -/
theorem finish_ok (hT : TablesOk (bases P Q) T) (hg : Constants g) (hb : ∀ i < 4, d.bits i < 2 ^ 192) :
    let r := finish (front T g d)
    r.2.2 ≠ 0 → Rep.jac (total P Q d 0) r.1 r.2.1 r.2.2 := by
  intro r hz
  have hs := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have col := fun c hc => column_ok (d := d) hT hg (right_ne_zero_of_mul hs) (c := c) hc
  simp only [r, finish] at hz ⊢
  generalize (4 * all fun l => (front T g d l).getD 13 0) = s at *
  generalize column (front T g d) = cl at *
  have top : total P Q d 24 = 0 := by
    have : ∀ i < 4, upper (d.bits i) 24 = 0 := fun i hi => by
      rw [upper, Nat.div_eq_of_lt ((hb i hi).trans_eq (by norm_num))]; rfl
    simp [total, this]
  have key : ∀ j ≤ 23, (horner cl s j).Z ≠ 0 →
      Stands (sgn (decide (j % 2 = 1)) • total P Q d (23 - j)) s (horner cl s j) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      obtain ⟨x, y, a, -, ex, ey⟩ := col 23 (by omega)
      have := total_step (P := P) (Q := Q) (d := d) (c := 23) (by omega)
      rw [top, zsmul_zero, zsmul_zero, zero_add] at this
      rw [← this] at a
      exact ⟨x, y, a, mul_ne_zero three_ne384 hs, by simp only [horner, ex]; ring, by simp only [horner, ey]; ring,
        by simp only [horner, ex]; ring⟩
    | succ j ih =>
      intro hj hz
      have z₁ : (dbl^[8] (horner cl s j)).Z ≠ 0 := fun e => hz (by rw [horner, add_Z, e]; ring)
      have := add_ok (dbls_ok (ih (by omega) (dbls_Z 8 z₁)) 8) (col (22 - j) (by omega)) hz
      have st := total_step (P := P) (Q := Q) (d := d) (c := 22 - j) (by omega)
      rw [show flip (22 - j) = decide (j % 2 = 1) from decide_eq_decide.2 (by omega),
        show 22 - j + 1 = 23 - j by omega] at st
      rw [show ((-2 : ℤ) ^ 8) = 256 by norm_num, ← st, ← neg_zsmul, ← sgn_not] at this
      rwa [show 23 - (j + 1) = 22 - j by omega, show decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) by
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.add_mod, h]]
  obtain ⟨x, y, a, -, ex, ey, -⟩ := key 23 le_rfl (right_ne_zero_of_mul hz)
  exact ⟨x, -y, by simpa [sgn] using a.neg, hz, by rw [ex]; ring, by rw [ey]; ring⟩

theorem finish_of (hT : TablesOk (bases P Q) T) (hg : Constants g) {u v w₀ w₁ : ℕ} {s₀ s₁ s₂ : Bool}
    (hu : u < 2 ^ 192) (hv : v < 2 ^ 192) (h₀ : w₀ < 2 ^ 192) (h₁ : w₁ < 2 ^ 192) {r : P384.F × P384.F × P384.F}
    (e : r = finish (front T g (.of u v w₀ w₁ s₀ s₁ s₂))) (hz : r.2.2 ≠ 0) :
    Rep.jac ((sgn s₀ * upper u 0) • P + (sgn s₁ * upper v 0) • Q +
      (sgn s₂ * (upper w₀ 0 + upper w₁ 0 * 2 ^ 192)) • P384.G) r.1 r.2.1 r.2.2 := by
  subst e
  exact finish_ok hT hg (fun i hi => by interval_cases i; exacts [hu, hv, h₀, h₁]) hz

private theorem split384 {k : ℕ} (ho : k % 2 = 1) (hk : k < 2 ^ 384) :
    signBits 384 k % 2 ^ 192 < 2 ^ 192 ∧ signBits 384 k / 2 ^ 192 < 2 ^ 192 ∧
      upper (signBits 384 k % 2 ^ 192) 0 + upper (signBits 384 k / 2 ^ 192) 0 * 2 ^ 192 = k := by
  have e : signBits 384 k % 2 ^ 192 + 2 ^ 192 * (signBits 384 k / 2 ^ 192) = k / 2 + 2 ^ 383 := Nat.mod_add_div _ _
  have l : signBits 384 k % 2 ^ 192 < 2 ^ 192 := Nat.mod_lt _ (by positivity)
  generalize signBits 384 k % 2 ^ 192 = u at *
  generalize signBits 384 k / 2 ^ 192 = v at *
  simp only [upper, pow_zero, Nat.div_one, Nat.sub_zero]
  omega

private theorem odd_lt {k : ℕ} (hk : k % 2 = 1 ∨ k ≤ params384.n) (h : k < 2 ^ 384) :
    (makeOdd params384.n k).1 % 2 = 1 ∧ (makeOdd params384.n k).1 < 2 ^ 384 ∧
      ∀ A : P384.Point, (sgn (makeOdd params384.n k).2 * (makeOdd params384.n k).1) • A = k • A := by
  have hn : params384.n % 2 = 1 ∧ params384.n < 2 ^ 384 := by decide +kernel
  unfold makeOdd
  split
  · exact ⟨‹_›, h, fun A => by simp [sgn]⟩
  · rename_i e
    have : k ≤ params384.n := by omega
    refine ⟨by simp only; omega, by simp only; omega, fun A => ?_⟩
    have : (params384.n : ℤ) • A = 0 := by rw [natCast_zsmul]; exact P384.n_smul A
    simp only [sgn, ite_true, Nat.cast_sub ‹k ≤ _›]
    rw [← natCast_zsmul]
    linear_combination (norm := module) (-1 : ℤ) • this

/-- STATUS: P-384, IFMA-512 design, variable time: if the constant tables are right, the field-level model gives
`Z = 0` or Jacobian coordinates of `[a] G + [b] P`, for every point `P = (x, y)` of the curve and `a, b < n`. -/
theorem coreMul2_correct (hg : Constants g) {x y : P384.F} (hP : IsAff P x y) {a b : ℕ} (ha : a < P384.n)
    (hb : b < P384.n) :
    let r := coreMul2 g a b x y
    r.2.2 ≠ 0 → Rep.jac (a • P384.G + b • P) r.1 r.2.1 r.2.2 := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  obtain ⟨a₁, a₂, a₃⟩ := odd_lt (.inr ha.le) (ha.trans hn)
  obtain ⟨b₁, b₂, b₃⟩ := odd_lt (.inr hb.le) (hb.trans hn)
  obtain ⟨s₁, s₂, s₃⟩ := split384 a₁ a₂
  obtain ⟨t₁, t₂, t₃⟩ := split384 b₁ b₂
  have hq := (dbls_ok (chain_ok (first_ok hP) rfl).2.2 185).one
  have hT := tables_ok (first_ok hP) hq rfl rfl
  rw [mul_one, mul_comm, smul_smul, show (-2 : ℤ) ^ 185 * -128 = 2 ^ 192 by decide +kernel] at hT
  intro r hz
  refine jac_congr (finish_of hT hg t₁ t₂ s₁ s₂ (by simp only [r]; rw [coreMul2, tablesMul2, digitsMul2]) hz) ?_
  rw [s₃, a₃, ← b₃, ← t₃]
  generalize (2 : ℤ) ^ 192 = w
  module

theorem sumHalf_correct (hg : Constants g) {p q : P384.F × P384.F} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2)
    {k : ℕ → ℕ} {m : ℕ → Bool} (h : HalfOk k m) :
    let r := sumHalf g k m p q
    r.2.2 ≠ 0 → Rep.jac ((sgn (m 0) * k 0) • P + (sgn (m 1) * k 1) • Q +
      (sgn (m 2) * k 2 + sgn (m 3) * k 3 * 2 ^ 192) • P384.G) r.1 r.2.1 r.2.2 := by
  intro r hz
  obtain ⟨o₀, o₁, lt, em, hw⟩ := h
  have l₀ := lt 0 (by omega); have l₁ := lt 1 (by omega); have l₂ := lt 2 (by omega); have l₃ := lt 3 (by omega)
  obtain ⟨a₁, a₂, a₃⟩ := odd_lt hw (by omega)
  obtain ⟨s₁, s₂, s₃⟩ := split384 a₁ a₂
  have hf : ∀ {k}, k % 2 = 1 → k < 2 ^ 192 → signBits 192 k < 2 ^ 192 ∧ upper (signBits 192 k) 0 = k := fun ho hk => by
    simp only [upper, signBits, pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_one_sub_one]
    omega
  refine jac_congr (finish_of (tables_ok (first_ok hP) (first_ok hQ) rfl rfl) hg (hf o₀ l₀).1 (hf o₁ l₁).1 s₁ s₂
    (by simp only [r]; rw [sumHalf, digitsHalf]) hz) ?_
  rw [(hf o₀ l₀).2, (hf o₁ l₁).2, s₃, sgn_xor, ← em, mul_assoc (sgn (m 2)) (sgn _), mul_smul (sgn (m 2)) (sgn _ * _), a₃,
    ← natCast_zsmul]
  push_cast
  generalize (2 : ℤ) ^ 192 = w
  module

/-- STATUS: P-384, IFMA-512 design, variable time: if the constant tables are right, the model for half-size numbers
gives `Z = 0`, or the mask is set and the result is `± [k₀] P ± [k₁] Q ± [k₂] G ± [k₃] 2 ^ 192 G`. -/
theorem coreHalf_correct (hg : Constants g) {p q : P384.F × P384.F} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2)
    (k : ℕ → ℕ) (m : ℕ → Bool) (good : Bool) :
    let r := coreHalf g k m good p q
    r.2.2 ≠ 0 → good ∧ Rep.jac ((sgn (m 0) * k 0) • P + (sgn (m 1) * k 1) • Q +
      (sgn (m 2) * k 2 + sgn (m 3) * k 3 * 2 ^ 192) • P384.G) r.1 r.2.1 r.2.2 := by
  rw [coreHalf]
  split
  · rename_i h
    exact fun hz => ⟨h.1, sumHalf_correct hg hP hQ h.2 hz⟩
  · exact fun hz => absurd rfl hz

/-! ## The stored constant tables -/

open Isa NistP.Word NistP.Sched

asm_words tableWords "tables/P384Ifma512.S" "table"

/-- 128 entries of twelve words, `x` and `y`. -/
def pairsOf (ws : List W) : List (Int × Int) :=
  (rows 12 128 ws).map fun r => ((packWords (r.take 6) : Nat), (packWords (r.drop 6) : Nat))

def stored : List (List (Int × Int)) := [pairsOf tableWords, pairsOf (tableWords.drop 1536)]

def oddTables : List Table := [combTable 0 1 7, combTable 192 1 7]

theorem stored_check : areCombs params384 ⟨1, 0, 1, 0⟩ (params384.gx, params384.gy) oddTables stored = true := by
  decide +kernel

/-- Entry `i` of table `t` as field elements. -/
def pair (t i : ℕ) : P384.F × P384.F := (tabX ⟨1, 0, 1, 0⟩ stored t i, tabY ⟨1, 0, 1, 0⟩ stored t i)

theorem constants : Constants pair := fun s hs i hi => by
  have e : ∀ i < 128, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 ∧
      (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 192 := by decide +kernel
  interval_cases s
  · rw [← (e i hi).1]; exact holds_of_areCombs P384.G_isAff stored_check 0 (by decide) i hi
  · change IsAff (_ • _ • P384.G) _ _
    rw [← mul_smul, ← (e i hi).2]; exact holds_of_areCombs P384.G_isAff stored_check 1 (by decide) i hi

/-- STATUS: P-384, IFMA-512 design, variable time: with the stored tables, the model gives
`Z = 0` or Jacobian coordinates of `[a] G + [b] P`, for every point `P = (x, y)` of the curve and `a, b < n`. -/
theorem coreMul2_shipped {x y : P384.F} (hP : IsAff P x y) {a b : ℕ} (ha : a < P384.n) (hb : b < P384.n) :
    let r := coreMul2 pair a b x y
    r.2.2 ≠ 0 → Rep.jac (a • P384.G + b • P) r.1 r.2.1 r.2.2 :=
  coreMul2_correct constants hP ha hb

end NistP.Models.Vartime.P384Ifma512
