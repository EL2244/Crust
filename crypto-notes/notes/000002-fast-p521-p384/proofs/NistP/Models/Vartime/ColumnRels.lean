import NistP.Spec.P384
import NistP.Scalar.Recode
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Sums by columns: the relations at an exceptional addition

Four numbers are written in columns of odd digits; they multiply two points, `G` and `2 ^ 192 G`. A column adds its multiples of the two
points, then those of `G`, and Horner's rule joins the columns. An addition of equal or opposite points is a relation among the points.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime

/-- `d t c` is the digit of number `t` in column `c < m` and `u t c` the value of its columns from `c` up, at `w` doublings a column. -/
structure Columns (m w : ℕ) (D : ℤ) (d u : ℕ → ℕ → ℤ) : Prop where
  top : ∀ t < 4, u t m = 0
  step : ∀ t < 4, ∀ c < m, u t c = 2 ^ w * u t (c + 1) + d t c
  odd : ∀ t < 4, ∀ c < m, d t c % 2 = 1
  size : ∀ t < 4, ∀ c < m, |d t c| ≤ D

abbrev Four := ℤ × ℤ × ℤ × ℤ

/-- The six relations of column `c`: two for the sum of the multiples of the two points, two for the sum with those of `G`, two for
the step of Horner's rule. -/
def columnAt (d u : ℕ → ℕ → ℤ) (c : ℕ) : List Four :=
  [(d 0 c, d 1 c, 0, 0), (d 0 c, -d 1 c, 0, 0), (d 0 c, d 1 c, d 2 c, d 3 c), (d 0 c, d 1 c, -d 2 c, -d 3 c),
    (u 0 c, u 1 c, u 2 c, u 3 c), (u 0 c - 2 * d 0 c, u 1 c - 2 * d 1 c, u 2 c - 2 * d 2 c, u 3 c - 2 * d 3 c)]

def columnRels (m : ℕ) (d u : ℕ → ℕ → ℤ) : List Four := (List.range m).flatMap (columnAt d u)

/-- The coefficients of the two points and of `G`. -/
def Four.three (r : Four) : ℤ × ℤ × ℤ := (r.1, r.2.1, r.2.2.1 + r.2.2.2 * 2 ^ 192)

/-- The coefficients of `G` and of the first point, if the second is `2 ^ 192` times the first. -/
def Four.two (r : Four) : ℤ × ℤ := (r.2.2.1 + r.2.2.2 * 2 ^ 192, r.1 + r.2.1 * 2 ^ 192)

noncomputable def Four.point (P Q : P384.Point) (r : Four) : P384.Point :=
  r.1 • P + r.2.1 • Q + (r.2.2.1 + r.2.2.2 * 2 ^ 192) • P384.G

theorem length_columnRels (m d u) : (columnRels m d u).length = 6 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [columnRels, List.range_succ, List.flatMap_append, List.length_append, ← columnRels, ih]; simp [columnAt]; ring

theorem mem_columnRels {m d u r} : r ∈ columnRels m d u ↔ ∃ c < m, r ∈ columnAt d u c := by
  simp [columnRels]

theorem odd_small_ne {P : P384.Point} (hP : P ≠ 0) {k : ℤ} (ho : k % 2 = 1) (hk : |k| < P384.n) : k • P ≠ 0 := fun e => by
  have := Int.eq_zero_of_abs_lt_dvd ((P384.zsmul_eq_zero_iff hP k).1 e) hk
  omega

theorem not_dvd_of_odd_small {k : ℤ} (ho : k % 2 = 1) (hk : |k| < P384.n) : ¬ (P384.n : ℤ) ∣ k := fun e => by
  have := Int.eq_zero_of_abs_lt_dvd e hk
  omega

theorem not_dvd_signed (s : Bool) {v : ℤ} (o : v % 2 = 1) (l : |v| < 2 * params384.n) (h1 : v ≠ params384.n) (h2 : v ≠ -params384.n) :
    ¬ (P384.n : ℤ) ∣ sgn s * v := fun e => by
  replace e : (params384.n : ℤ) ∣ v := by
    cases s
    exacts [(one_mul v ▸ e :), (dvd_neg.1 (neg_one_mul v ▸ e) :)]
  obtain ⟨j, rfl⟩ := e
  rw [abs_mul, abs_of_nonneg (by positivity), mul_comm] at l
  have := abs_lt.1 (lt_of_mul_lt_mul_right l (by positivity))
  obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  all_goals simp at o h1 h2

/-- Neither equal nor opposite. -/
def Apart (A B : P384.Point) : Prop := A ≠ B ∧ A ≠ -B

theorem Apart.of {A B : P384.Point} (h : A + B ≠ 0 ∧ A - B ≠ 0) : Apart A B :=
  ⟨sub_ne_zero.1 h.2, fun e => h.1 (by rw [e, neg_add_cancel])⟩

theorem Apart.signs {A B : P384.Point} (h : Apart A B) (s t : Bool) : Apart (sgn s • A) (sgn t • B) := by
  have n : Apart (-A) B := ⟨fun e => h.2 (neg_eq_iff_eq_neg.1 e), fun e => h.1 (neg_injective e)⟩
  have r : ∀ {A B : P384.Point}, Apart A B → Apart A (-B) := fun h => ⟨h.2, by rw [neg_neg]; exact h.1⟩
  cases s <;> cases t <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
  exacts [h, r h, n, r n]

theorem apart_mul {P : P384.Point} (hP : P ≠ 0) {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : |a| + |b| < P384.n) :
    Apart (a • P) (b • P) :=
  .of ⟨by rw [← add_zsmul]; exact odd_small_ne hP (by omega) ((abs_add_le _ _).trans_lt hn),
    by rw [show a • P - b • P = (a - b) • P by module]; exact odd_small_ne hP (by omega) ((abs_sub _ _).trans_lt hn)⟩

/-- No relation of the list holds. -/
def NoRel (P Q : P384.Point) (m : ℕ) (d u : ℕ → ℕ → ℤ) : Prop := ∀ r ∈ columnRels m d u, r.point P Q ≠ 0

theorem NoRel.at {P Q m d u c} (h : NoRel P Q m d u) (hc : c < m) :
    let A := d 0 c • P
    let B := d 1 c • Q
    let Γ := (d 2 c + d 3 c * 2 ^ 192) • P384.G
    let S := u 0 c • P + u 1 c • Q + (u 2 c + u 3 c * 2 ^ 192) • P384.G
    A + B ≠ 0 ∧ A - B ≠ 0 ∧ A + B + Γ ≠ 0 ∧ A + B - Γ ≠ 0 ∧ S ≠ 0 ∧ S - (2 : ℤ) • (A + B + Γ) ≠ 0 := by
  have k := fun r (hr : r ∈ columnAt d u c) => h r (mem_columnRels.2 ⟨c, hc, hr⟩)
  simp only [columnAt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Four.point] at k
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  generalize (2 : ℤ) ^ 192 = w at *
  exact ⟨fun e => k1 (by rw [← e]; module), fun e => k2 (by rw [← e]; module), k3, fun e => k4 (by rw [← e]; module), k5,
    fun e => k6 (by rw [← e]; module)⟩

namespace Columns
variable {m w : ℕ} {D : ℤ} {d u : ℕ → ℕ → ℤ} (h : Columns m w D d u)
include h

theorem upper_le {t : ℕ} (ht : t < 4) : ∀ j ≤ m, (2 ^ w - 1) * |u t (m - j)| ≤ D * (2 ^ (w * j) - 1)
  | 0, _ => by simp [h.top t ht]
  | j + 1, hj => by
    have ih := upper_le ht j (by omega)
    have s := h.step t ht (m - (j + 1)) (by omega)
    have z := h.size t ht (m - (j + 1)) (by omega)
    rw [show m - (j + 1) + 1 = m - j by omega] at s
    have a : |u t (m - (j + 1))| ≤ 2 ^ w * |u t (m - j)| + D := by
      rw [s]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by positivity)]; omega)
    have p : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    rw [mul_add, mul_one, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 p), mul_le_mul_of_nonneg_left ih (zero_le_one.trans p)]

theorem lower_le {t : ℕ} (ht : t < 4) : ∀ c ≤ m, (2 ^ w - 1) * |u t 0 - 2 ^ (w * c) * u t c| ≤ D * (2 ^ (w * c) - 1)
  | 0, _ => by simp
  | c + 1, hc => by
    have ih := lower_le ht c (by omega)
    have z := h.size t ht c (by omega)
    have a : |u t 0 - 2 ^ (w * (c + 1)) * u t (c + 1)| ≤ |u t 0 - 2 ^ (w * c) * u t c| + 2 ^ (w * c) * D := by
      rw [show u t 0 - 2 ^ (w * (c + 1)) * u t (c + 1) = u t 0 - 2 ^ (w * c) * u t c + 2 ^ (w * c) * d t c by
        rw [h.step t ht c (by omega), mul_add w, mul_one, pow_add]; ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (w * c))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left z (by positivity)))
    have p : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    rw [mul_add w, mul_one, pow_add] at a ⊢
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 p)]

theorem upper_odd (hw : 0 < w) {t c : ℕ} (ht : t < 4) (hc : c < m) : u t c % 2 = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have := h.odd t ht c hc
  rw [h.step t ht c hc, pow_succ, mul_right_comm]
  omega

/-- The first coefficient of each relation is odd, and the first two are small. -/
theorem shape (hw : 0 < w) {c : ℕ} (hc : c < m) {B : ℤ} (hB : ∀ t < 2, |u t c| + 2 * D ≤ B) {r : Four} (hr : r ∈ columnAt d u c) :
    r.1 % 2 = 1 ∧ |r.1| ≤ B ∧ |r.2.1| ≤ B := by
  have o := h.odd 0 (by omega) c hc
  have o' := h.upper_odd hw (t := 0) (by omega) hc
  have s0 := abs_le.1 (h.size 0 (by omega) c hc)
  have s1 := abs_le.1 (h.size 1 (by omega) c hc)
  have b0 := hB 0 (by omega)
  have b1 := hB 1 (by omega)
  have a0 := abs_le.1 (le_refl |u 0 c|)
  have a1 := abs_le.1 (le_refl |u 1 c|)
  simp only [columnAt, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [abs_le] <;> omega

/-- With numbers of half the length no relation vanishes modulo `n`. -/
theorem three_ne (hw : 0 < w) (hD : D = 2 ^ w - 1) (hn : 2 ^ (w * m) + 2 * D < P384.n) {r : Four} (hr : r ∈ columnRels m d u) :
    ¬ (P384.n : ℤ) ∣ r.1 := by
  obtain ⟨c, hc, hr⟩ := mem_columnRels.1 hr
  have p : (0 : ℤ) < 2 ^ w - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) hw.ne')
  have := h.shape hw hc (B := 2 ^ (w * m) + 2 * D) (fun t ht => by
    have := h.upper_le (t := t) (by omega) (m - c) (by omega)
    rw [show m - (m - c) = c by omega, hD] at this
    have e : (2 : ℤ) ^ (w * (m - c)) ≤ 2 ^ (w * m) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have := le_of_mul_le_mul_left this p
    omega) hr
  exact not_dvd_of_odd_small this.1 (this.2.1.trans_lt hn)

/-- With one point in two parts, only the last step of Horner's rule can have a coefficient of the point that vanishes modulo `n`. -/
theorem two_ne (hw : 0 < w) {B : ℤ} (hB : D * (2 ^ (w * (m - 1)) - 1) ≤ (2 ^ w - 1) * B) (hn : (B + 2 * D) * (1 + 2 ^ 192) < P384.n)
    (h0 : ¬ (P384.n : ℤ) ∣ u 0 0 + u 1 0 * 2 ^ 192) (h1 : ¬ (P384.n : ℤ) ∣ u 0 0 - 2 * d 0 0 + (u 1 0 - 2 * d 1 0) * 2 ^ 192)
    {r : Four} (hr : r ∈ columnRels m d u) : ¬ (P384.n : ℤ) ∣ r.two.2 := by
  obtain ⟨c, hc, hr⟩ := mem_columnRels.1 hr
  have p : (0 : ℤ) < 2 ^ w - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) hw.ne')
  have D0 : 0 ≤ D := (abs_nonneg _).trans (h.size 0 (by omega) c hc)
  have small : ∀ {a b : ℤ}, a % 2 = 1 → |a| ≤ B + 2 * D → |b| ≤ B + 2 * D → ¬ (P384.n : ℤ) ∣ a + b * 2 ^ 192 := fun {a b} o ha hb =>
    not_dvd_of_odd_small (by rw [show (2 : ℤ) ^ 192 = 2 ^ 191 * 2 from pow_succ 2 191, ← mul_assoc]; omega) <|
      lt_of_le_of_lt ((abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 192), mul_add, mul_one]
        exact add_le_add ha (mul_le_mul_of_nonneg_right hb (by positivity)))) hn
  have up : ∀ t < 2, ∀ c, 0 < c → c ≤ m → |u t c| ≤ B := fun t ht c h1 h2 => by
    have := h.upper_le (t := t) (by omega) (m - c) (by omega)
    rw [show m - (m - c) = c by omega] at this
    have e : (2 : ℤ) ^ (w * (m - c)) ≤ 2 ^ (w * (m - 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    exact le_of_mul_le_mul_left ((this.trans (mul_le_mul_of_nonneg_left (by omega) D0)).trans hB) p
  rcases Nat.eq_zero_or_pos c with rfl | c0
  · have B0 : 0 ≤ B := (abs_nonneg _).trans (up 0 (by omega) m hc le_rfl)
    have o := h.odd 0 (by omega) 0 hc
    have s0 : |d 0 0| ≤ B + 2 * D := (h.size 0 (by omega) 0 hc).trans (by omega)
    have s1 : |d 1 0| ≤ B + 2 * D := (h.size 1 (by omega) 0 hc).trans (by omega)
    simp only [columnAt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [small o s0 s1, small o s0 (by rwa [abs_neg]), small o s0 s1, small o s0 s1, h0, h1]
  · obtain ⟨a, b, e⟩ := h.shape hw hc (B := B + 2 * D) (fun t ht => by have := up t ht c c0 hc.le; omega) hr
    exact small a b e

end Columns

end NistP.Models.Vartime
