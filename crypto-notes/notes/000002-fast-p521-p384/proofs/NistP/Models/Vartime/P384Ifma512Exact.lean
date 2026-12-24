import NistP.Models.Vartime.P384Ifma512
import NistP.Models.Vartime.ColumnRels
import Batteries.Tactic.OpenPrivate
/-!
# P-384, IFMA-512 design, variable time: `Z = 0` only if a relation of the columns holds
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma512
open NistP.Formulas NistP.Models.P384Ifma512
open private point_low point_high value_lt dbls_ok chain_ok total_step upper_step split384 odd_lt from NistP.Models.Vartime.P384Ifma512

local notation "Stands" => NistP.Models.P384Ifma512.Holds

/-- The digit of number `t` in column `c`, and the value of its columns from `c` up, with the sign of its term. -/
def Digits.col (d : Digits) (t c : ℕ) : ℤ := sgn (d.sign (min t 2)) * (2 * byte (d.bits t) c - 255)

def Digits.up (d : Digits) (t c : ℕ) : ℤ := sgn (d.sign (min t 2)) * upper (d.bits t) c

def Digits.rels (d : Digits) : List Four := columnRels 24 d.col d.up

theorem Digits.columns {d : Digits} (hb : ∀ i < 4, d.bits i < 2 ^ 192) : Columns 24 8 255 d.col d.up where
  top t ht := by rw [Digits.up, upper, Nat.div_eq_of_lt ((hb t ht).trans_eq (by norm_num))]; simp
  step t _ c hc := by rw [Digits.up, Digits.up, Digits.col, upper_step _ hc]; ring
  odd t _ c _ := by rw [Digits.col]; cases d.sign (min t 2) <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> omega
  size t _ c _ := by
    have : byte (d.bits t) c < 256 := Nat.mod_lt _ (by omega)
    rw [Digits.col, abs_le]; cases d.sign (min t 2) <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> omega

variable {P Q : P384.Point} {T : List P384.F} {g : ℕ → ℕ → P384.F × P384.F} {d : Digits}

private theorem digit_odd (d : Digits) (t c : ℕ) : (sgn (flip c) * d.digit t c) % 2 = 1 ∧ |sgn (flip c) * d.digit t c| ≤ 255 := by
  have := value_lt d t c
  have h : half t ≤ 128 := by unfold half; split <;> omega
  rw [Digits.digit, abs_le]
  cases flip c <;> cases d.sign (t / 2) <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- Two entries for one point, the second `k` times as far, are neither equal nor opposite. -/
private theorem pair_ne {A : P384.Point} (hA : A ≠ 0) {a b k : ℤ} (ha : a % 2 = 1 ∧ |a| ≤ 255) (hb : |b| ≤ 255) (hk : k % 2 = 0)
    (h0 : 0 ≤ k) (hn : 255 + 255 * k < P384.n) : a • A ≠ b • k • A ∧ a • A ≠ -(b • k • A) := by
  have key : ∀ c : ℤ, |c| ≤ 255 → (a + c * k) • A ≠ 0 := fun c hc => odd_small_ne hA
    (by rw [Int.add_emod, Int.mul_emod, hk]; omega)
    (lt_of_le_of_lt ((abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg h0]; exact add_le_add ha.2 (mul_le_mul_of_nonneg_right hc h0))) hn)
  exact ⟨fun e => key (-b) (by rwa [abs_neg]) (by linear_combination (norm := module) e),
    fun e => key b hb (by linear_combination (norm := module) e)⟩

private theorem terms (c : ℕ) :
    term P Q d 0 c + term P Q d 1 c = sgn (flip c) • d.col 0 c • P ∧ term P Q d 2 c + term P Q d 3 c = sgn (flip c) • d.col 1 c • Q ∧
    term P Q d 4 c + term P Q d 5 c = sgn (flip c) • (d.col 2 c + d.col 3 c * 2 ^ 192) • P384.G := by
  have lo : ∀ i < 2, (byte (d.bits i) c : ℤ) = d.value (2 * i) c + 16 * d.value (2 * i + 1) c := fun i hi => by
    have e : d.value (2 * i) c = byte (d.bits i) c % 16 ∧ d.value (2 * i + 1) c = byte (d.bits i) c / 16 := by
      interval_cases i <;> exact ⟨rfl, rfl⟩
    rw [e.1, e.2]
    have := Nat.mod_add_div (byte (d.bits i) c) 16
    omega
  have h₀ := lo 0 (by omega)
  have h₁ := lo 1 (by omega)
  change _ • P + _ • (16 : ℤ) • P = _ ∧ _ • Q + _ • (16 : ℤ) • Q = _ ∧ _ • P384.G + _ • (2 : ℤ) ^ 192 • P384.G = _
  generalize (2 : ℤ) ^ 192 = w
  simp only [Digits.col, h₀, h₁, Digits.digit, half, Nat.reduceLT, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true,
    ite_false, Nat.lt_irrefl, Nat.cast_ofNat, show d.value 4 c = byte (d.bits 2) c from rfl, show d.value 5 c = byte (d.bits 3) c from rfl,
    show min 0 2 = 0 from rfl, show min 1 2 = 1 from rfl, show min 2 2 = 2 from rfl, show min 3 2 = 2 from rfl]
  refine ⟨?_, ?_, ?_⟩ <;> module

private theorem signed_ne {A B : P384.Point} (s : Bool) (h : A + B ≠ 0 ∧ A - B ≠ 0) :
    sgn s • A ≠ sgn s • B ∧ sgn s • A ≠ -(sgn s • B) := by
  cases s <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;>
    exact ⟨fun e => h.2 (by first | linear_combination (norm := module) e | linear_combination (norm := module) -e),
      fun e => h.1 (by first | linear_combination (norm := module) e | linear_combination (norm := module) -e)⟩

/-- The additions inside column `c` meet no equal or opposite points. -/
private theorem column_ne (hP : P ≠ 0) (hQ : Q ≠ 0) (h : NoRel P Q 24 d.col d.up) {c : ℕ} (hc : c < 24) :
    let t := fun i => term P Q d i c
    (t 0 ≠ t 1 ∧ t 0 ≠ -t 1) ∧ (t 2 ≠ t 3 ∧ t 2 ≠ -t 3) ∧ (t 4 ≠ t 5 ∧ t 4 ≠ -t 5) ∧ (t 0 + t 1 ≠ t 2 + t 3 ∧ t 0 + t 1 ≠ -(t 2 + t 3)) ∧
      (t 0 + t 1 + t 2 + t 3 ≠ t 4 + t 5 ∧ t 0 + t 1 + t 2 + t 3 ≠ -(t 4 + t 5)) := by
  obtain ⟨e0, e1, e2⟩ := terms (P := P) (Q := Q) (d := d) c
  obtain ⟨k1, k2, k3, k4, -⟩ := h.at hc
  refine ⟨pair_ne hP (digit_odd d 0 c) (digit_odd d 1 c).2 rfl (by norm_num) (by decide +kernel),
    pair_ne hQ (digit_odd d 2 c) (digit_odd d 3 c).2 rfl (by norm_num) (by decide +kernel),
    pair_ne P384.G_ne_zero (digit_odd d 4 c) (digit_odd d 5 c).2 (by decide +kernel) (by positivity) (by decide +kernel), ?_, ?_⟩
  · rw [e0, e1]; exact signed_ne _ ⟨k1, k2⟩
  · rw [add_assoc (_ + _), e0, e1, e2, ← zsmul_add]; exact signed_ne _ ⟨k3, k4⟩

theorem lane_ne (hT : TablesOk (bases P Q) T) (hg : Constants g) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : NoRel P Q 24 d.col d.up)
    {l : ℕ} (hl : l < 8) : (front T g d l).getD 13 0 ≠ 0 := by
  obtain ⟨xA0, nA0, xB0, nB0, xA1, nA1, xB1, nB1, xA2, nA2, xB2, nB2, c, z, e⟩ :=
    three_columns_to_pairs.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have ef : front T g d l = _ := e
  rw [ef]
  change z ≠ 0
  have lo := fun t ht c => point_low (g := g) (d := d) hT (t := t) ht c
  have hi := fun t ht ht' c => point_high (P := P) (Q := Q) (T := T) (d := d) hg (t := t) ht ht' c
  obtain ⟨x0, x1, x2, x3, x4⟩ := column_ne hP hQ h (c := l) (by omega)
  obtain ⟨y0, y1, y2, y3, y4⟩ := column_ne hP hQ h (c := 8 + l) (by omega)
  obtain ⟨z0, z1, z2, z3, z4⟩ := column_ne hP hQ h (c := 16 + l) (by omega)
  obtain ⟨a0, b0, a1, b1, a2, b2, rfl⟩ := three_columns_to_pairs.correct two_ne384 three_ne384
    (lo 0 (by omega) l) (lo 1 (by omega) l) (lo 2 (by omega) l) (lo 3 (by omega) l)
    (hi 4 (by omega) (by omega) l) (hi 5 (by omega) (by omega) l)
    (lo 0 (by omega) (8 + l)) (lo 1 (by omega) (8 + l)) (lo 2 (by omega) (8 + l)) (lo 3 (by omega) (8 + l))
    (hi 4 (by omega) (by omega) (8 + l)) (hi 5 (by omega) (by omega) (8 + l))
    (lo 0 (by omega) (16 + l)) (lo 1 (by omega) (16 + l)) (lo 2 (by omega) (16 + l)) (lo 3 (by omega) (16 + l))
    (hi 4 (by omega) (by omega) (16 + l)) (hi 5 (by omega) (by omega) (16 + l)) e
    x0.1 x0.2 x1.1 x1.2 x2.1 x2.2 x3.1 (by simpa only [neg_add', neg_add_rev] using x3.2)
    y0.1 y0.2 y1.1 y1.2 y2.1 y2.2 y3.1 (by simpa only [neg_add', neg_add_rev] using y3.2)
    z0.1 z0.2 z1.1 z1.2 z2.1 z2.2 z3.1 (by simpa only [neg_add', neg_add_rev] using z3.2)
  have gap : ∀ {A B : P384.Point} {x₁ n₁ x₂ n₂ : P384.F}, Rep.jacN A x₁ n₁ (2 * c) → Rep.jacN B x₂ n₂ (2 * c) → A ≠ B ∧ A ≠ -B →
      x₁ - x₂ ≠ 0 := fun h₁ h₂ k => (Over.sub_ne_zero_iff h₁.over.2 h₁.over.1 h₂.over.1).2
    ⟨sub_ne_zero.2 k.1, fun e => k.2 (eq_neg_of_add_eq_zero_left e)⟩
  exact mul_ne_zero (right_ne_zero_of_mul a0.over.2) (mul_ne_zero (mul_ne_zero (gap a0 b0 x4) (gap a1 b1 y4)) (gap a2 b2 z4))

private theorem total_eq (c : ℕ) :
    total P Q d c = d.up 0 c • P + d.up 1 c • Q + (d.up 2 c + d.up 3 c * 2 ^ 192) • P384.G := by
  simp only [total, Digits.up, show min 0 2 = 0 from rfl, show min 1 2 = 1 from rfl, show min 2 2 = 2 from rfl, show min 3 2 = 2 from rfl]
  generalize (2 : ℤ) ^ 192 = w
  module

/-- STATUS: P-384, IFMA-512 design, variable time: if the tables are right and none of the 144 relations of the columns holds,
the columns and Horner's rule give `Z ≠ 0`. -/
theorem finish_ne (hT : TablesOk (bases P Q) T) (hg : Constants g) (hb : ∀ i < 4, d.bits i < 2 ^ 192) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : NoRel P Q 24 d.col d.up) : (finish (front T g d)).2.2 ≠ 0 := by
  have l := fun l hl => lane_ne hT hg hP hQ h (l := l) hl
  have ha : all (fun l => (front T g d l).getD 13 0) ≠ 0 := by
    simp only [all, four, two, Nat.reduceMul, Nat.reduceAdd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (l _ (by omega)) (l _ (by omega))) (mul_ne_zero (l _ (by omega)) (l _ (by omega))))
      (mul_ne_zero (mul_ne_zero (l _ (by omega)) (l _ (by omega))) (mul_ne_zero (l _ (by omega)) (l _ (by omega))))
  have col := fun c hc => column_ok (d := d) hT hg ha (c := c) hc
  have four : (4 : P384.F) ≠ 0 := by rw [show (4 : P384.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne384 two_ne384
  have hs := mul_ne_zero four ha
  simp only [finish]
  generalize (4 * all fun l => (front T g d l).getD 13 0) = s at *
  generalize column (front T g d) = cl at *
  have top : total P Q d 24 = 0 := by
    have := (Digits.columns hb).top
    rw [total_eq, this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; simp
  have key : ∀ j ≤ 23, Stands (sgn (decide (j % 2 = 1)) • total P Q d (23 - j)) s (horner cl s j) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨x, y, a, -, ex, ey⟩ := col 23 (by omega)
      have := total_step (P := P) (Q := Q) (d := d) (c := 23) (by omega)
      rw [top, zsmul_zero, zsmul_zero, zero_add] at this
      rw [← this] at a
      exact ⟨x, y, a, mul_ne_zero three_ne384 hs, by simp only [horner, ex]; ring, by simp only [horner, ey]; ring,
        by simp only [horner, ex]; ring⟩
    | succ j ih =>
      intro hj
      have st := total_step (P := P) (Q := Q) (d := d) (c := 22 - j) (by omega)
      rw [show flip (22 - j) = decide (j % 2 = 1) from decide_eq_decide.2 (by omega), show 22 - j + 1 = 23 - j by omega] at st
      have a := dbls_ok (ih (by omega)) 8
      have c := col (22 - j) (by omega)
      rw [show ((-2 : ℤ) ^ 8) = 256 by norm_num] at a
      obtain ⟨e0, e1, e2⟩ := terms (P := P) (Q := Q) (d := d) (22 - j)
      obtain ⟨-, -, -, -, k5, k6⟩ := h.at (c := 22 - j) (by omega)
      rw [← total_eq] at k5 k6
      have ec : columnSum P Q d (22 - j) = sgn (decide (j % 2 = 1)) • (d.col 0 (22 - j) • P + d.col 1 (22 - j) • Q +
          (d.col 2 (22 - j) + d.col 3 (22 - j) * 2 ^ 192) • P384.G) := by
        rw [columnSum, add_assoc (_ + _) (term P Q d 2 _), e0, e1, e2,
          show flip (22 - j) = decide (j % 2 = 1) from decide_eq_decide.2 (by omega), zsmul_add, zsmul_add]
      have := a.add two_ne384 three_ne384 c ⟨a.choose_spec.choose_spec.1.ne_zero, c.choose_spec.choose_spec.1.ne_zero,
        fun e => k6 (by
          rw [e, ec] at st
          generalize decide (j % 2 = 1) = b at st
          cases b <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at st <;>
            first | linear_combination (norm := module) st | linear_combination (norm := module) -st),
        fun e => k5 (by
          rw [e, neg_add_cancel] at st
          generalize decide (j % 2 = 1) = b at st
          cases b <;> simpa [sgn] using st)⟩
      rw [← st, ← neg_zsmul, ← sgn_not] at this
      rwa [show 23 - (j + 1) = 22 - j by omega, show decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) by
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.add_mod, h]]
  obtain ⟨x, y, a, z, -⟩ := key 23 le_rfl
  have six : (-6 : P384.F) ≠ 0 := by rw [show (-6 : P384.F) = -(2 * 3) by norm_num]; exact neg_ne_zero.2 (mul_ne_zero two_ne384 three_ne384)
  exact mul_ne_zero (mul_ne_zero six hs) (left_ne_zero_of_mul z)

theorem finish_rel (hT : TablesOk (bases P Q) T) (hg : Constants g) (hb : ∀ i < 4, d.bits i < 2 ^ 192) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (z : (finish (front T g d)).2.2 = 0) : ∃ r ∈ d.rels, r.point P Q = 0 := by
  by_contra k
  exact finish_ne hT hg hb hP hQ (fun r hr e => k ⟨r, hr, e⟩) z

private theorem of_bits {u v w₀ w₁ : ℕ} {s₀ s₁ s₂ : Bool} (hu : u < 2 ^ 192) (hv : v < 2 ^ 192) (h₀ : w₀ < 2 ^ 192) (h₁ : w₁ < 2 ^ 192) :
    ∀ i < 4, (Digits.of u v w₀ w₁ s₀ s₁ s₂).bits i < 2 ^ 192 := fun i hi => by
  interval_cases i
  exacts [hu, hv, h₀, h₁]

/-! ## `[a] G + [b] P` -/

/-- The relations `α G + β P = 0` at which the sum for `a` and `b` may be inconclusive. -/
def mul2Rels (a b : ℕ) : List (ℤ × ℤ) := (digitsMul2 a b).rels.map Four.two

theorem bits_mul2 {a b : ℕ} (ha : a < P384.n) (hb : b < P384.n) : ∀ i < 4, (digitsMul2 a b).bits i < 2 ^ 192 := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  obtain ⟨a₁, a₂, -⟩ := odd_lt (.inr ha.le) (ha.trans hn)
  obtain ⟨b₁, b₂, -⟩ := odd_lt (.inr hb.le) (hb.trans hn)
  simp only [digitsMul2]
  exact of_bits (split384 b₁ b₂).1 (split384 b₁ b₂).2.1 (split384 a₁ a₂).1 (split384 a₁ a₂).2.1

/-- STATUS: P-384, IFMA-512 design, variable time: for `a, b < n` the model of `[a] G + [b] P` gives `Z = 0` only if one of the relations `mul2Rels a b` holds. -/
theorem coreMul2_exact (hg : Constants g) {x y : P384.F} (hP : IsAff P x y) {a b : ℕ} (ha : a < P384.n) (hb : b < P384.n)
    (z : (coreMul2 g a b x y).2.2 = 0) : ∃ r ∈ mul2Rels a b, r.1 • P384.G + r.2 • P = 0 := by
  have hq := (dbls_ok (chain_ok (first_ok hP) rfl).2.2 185).one
  have hT := tables_ok (first_ok hP) hq rfl rfl
  have hQ := hq.choose_spec.choose_spec.1.ne_zero
  rw [smul_smul, show (-2 : ℤ) ^ 185 * -128 = 2 ^ 192 by decide +kernel] at hT hQ
  rw [mul_one, mul_comm] at hT
  obtain ⟨r, hr, e⟩ := finish_rel hT hg (bits_mul2 ha hb) hP.ne_zero hQ (by rw [← z, coreMul2, tablesMul2])
  refine ⟨_, List.mem_map_of_mem hr, ?_⟩
  rw [← e, Four.point, Four.two]
  generalize (2 : ℤ) ^ 192 = w
  module

/-- The odd `b < n` for which the last step of Horner's rule adds two equal multiples of the point: `n - 510 * 2 ^ 192 - 230`. -/
def special : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffe01c7634d81f4372ddf581a0db248b0a77aecec196accc5288d

theorem mul2Rels_length (a b : ℕ) : (mul2Rels a b).length = 144 := by rw [mul2Rels, List.length_map, Digits.rels, length_columnRels]

private theorem last_ne {y u v : ℕ} (o : y % 2 = 1) (le : y < params384.n) (ne : y ≠ special) (hu : u < 2 ^ 192)
    (e : u + 2 ^ 192 * v = y / 2 + 2 ^ 383) {β : ℤ}
    (eβ : β = y - 2 * (2 * (u % 256 : ℕ) - 255) - 2 * (2 * (v % 256 : ℕ) - 255) * 2 ^ 192) :
    β % 2 = 1 ∧ |β| < 2 * params384.n ∧ β ≠ params384.n ∧ β ≠ -params384.n := by
  rw [show params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 by decide] at le ⊢
  simp only [special, Nat.reducePow, Int.reducePow, abs_lt] at *
  omega

/-- STATUS: P-384, IFMA-512 design: for `a, b < n` and `b` other than three values, no relation of `mul2Rels a b` has a coefficient of the point that
vanishes modulo `n`. -/
theorem mul2Rels_ne {a b : ℕ} (ha : a < P384.n) (hb : b < P384.n) (h : b ∉ [0, special, params384.n - special]) :
    ∀ r ∈ mul2Rels a b, ¬ (P384.n : ℤ) ∣ r.2 := by
  intro _ hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have hn : params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by decide
  obtain ⟨y, s, e, o, le, ne⟩ : ∃ y s, makeOdd params384.n b = (y, s) ∧ y % 2 = 1 ∧ y < params384.n ∧ y ≠ special := by
    change b < params384.n at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, special] at h
    unfold makeOdd special
    split
    · exact ⟨_, _, rfl, ‹_›, hb, h.2.1⟩
    · exact ⟨_, _, rfl, by omega, by omega, by omega⟩
  obtain ⟨t₁, t₂, t₃⟩ := split384 o (le.trans (by decide +kernel))
  refine (Digits.columns (bits_mul2 ha hb)).two_ne (B := 2 ^ 184) (by omega) (by decide +kernel) (by decide +kernel) ?_ ?_ hr
  · simp only [Digits.up, digitsMul2, Digits.of, e, List.getD_cons_zero, List.getD_cons_succ, show min 0 2 = 0 from rfl,
      show min 1 2 = 1 from rfl, mul_assoc, ← mul_add, t₃]
    exact not_dvd_signed s (by omega) (by rw [abs_lt]; omega) (by omega) (by omega)
  · simp only [Digits.up, Digits.col, digitsMul2, Digits.of, e, List.getD_cons_zero, List.getD_cons_succ, show min 0 2 = 0 from rfl,
      show min 1 2 = 1 from rfl]
    rw [show ∀ a b c e w : ℤ, sgn s * a - 2 * (sgn s * b) + (sgn s * c - 2 * (sgn s * e)) * w = sgn s * (a + c * w - 2 * b - 2 * e * w)
      by intros; ring, t₃]
    have := last_ne o le ne t₁ (Nat.mod_add_div _ _) rfl
    simp only [byte, pow_zero, Nat.div_one]
    exact not_dvd_signed s this.1 this.2.1 this.2.2.1 this.2.2.2

/-! ## Numbers of half the length -/

/-- The relations `α P + β Q + γ G = 0` at which the sum for the numbers `k` with the signs `m` may be inconclusive. -/
def halfRels (k : ℕ → ℕ) (m : ℕ → Bool) : List (ℤ × ℤ × ℤ) :=
  (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).rels.map Four.three

theorem bits_half {k m} (h : HalfOk k m) : ∀ i < 4, (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m).bits i < 2 ^ 192 := by
  obtain ⟨o₀, o₁, lt, em, hw⟩ := h
  have l₀ := lt 0 (by omega); have l₁ := lt 1 (by omega); have l₂ := lt 2 (by omega); have l₃ := lt 3 (by omega)
  obtain ⟨a₁, a₂, -⟩ := odd_lt hw (by omega)
  simp only [digitsHalf]
  exact of_bits (by unfold signBits; omega) (by unfold signBits; omega) (split384 a₁ a₂).1 (split384 a₁ a₂).2.1

/-- STATUS: P-384, IFMA-512 design, variable time: for numbers and signs that pass the tests, the model for half-size numbers gives
`Z = 0` only if one of the relations `halfRels k m` holds. -/
theorem sumHalf_exact (hg : Constants g) {p q : P384.F × P384.F} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2) {k m} (h : HalfOk k m)
    (z : (sumHalf g k m p q).2.2 = 0) : ∃ r ∈ halfRels k m, r.1 • P + r.2.1 • Q + r.2.2 • P384.G = 0 :=
  let ⟨_, hr, e⟩ := finish_rel (tables_ok (first_ok hP) (first_ok hQ) rfl rfl) hg (bits_half h) hP.ne_zero hQ.ne_zero z
  ⟨_, List.mem_map_of_mem hr, e⟩

theorem halfRels_length (k m) : (halfRels k m).length = 144 := by rw [halfRels, List.length_map, Digits.rels, length_columnRels]

/-- STATUS: P-384, IFMA-512 design: for numbers that pass the tests, no relation of `halfRels` has a coefficient of the first point that vanishes modulo `n`. -/
theorem halfRels_ne {k m} (h : HalfOk k m) : ∀ r ∈ halfRels k m, ¬ (P384.n : ℤ) ∣ r.1 := fun _ hq => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (Digits.columns (bits_half h)).three_ne (by omega) (by norm_num) (by decide +kernel) hr

end NistP.Models.Vartime.P384Ifma512
