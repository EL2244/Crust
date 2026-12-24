import MoulinCores.Proof.Verdict
import Common.Laws

/-! # Tails of numbers that are built digit by digit

A number under `M` whose tail is near that of a cut geometric number gets one more digit on top. The errors are read against `r^y`. -/
noncomputable section
namespace MoulinTables.Coin
open Common Finset Classical
open scoped ENNReal

/-- The chance of `y` or more. -/
def tail (p : PMF ℕ) (y : ℕ) : ℝ := (p.toOuterMeasure {x | y ≤ x}).toReal
/-- A digit of the distribution `d` on top of a number under `M`. -/
def atop {n : ℕ} (p : PMF ℕ) (M : ℕ) (d : PMF (Fin (n + 1))) : PMF ℕ := p.bind fun x => d.map fun j => x + M * j.val
/-- The mass of the digits from `a` on. -/
def from' {n : ℕ} (d : PMF (Fin (n + 1))) (a : ℕ) : ℝ := ∑ j with a ≤ j.val, (d j).toReal
/-- The number lies under `M`, and its tail is that of the cut geometric number within `dn` and `up`. -/
def Near (r : ℝ) (M : ℕ) (p : PMF ℕ) (dn up : ℝ) : Prop := (∀ x ∈ p.support, x < M) ∧
  ∀ b < M, -(dn * r ^ b) ≤ tail p b - (r ^ b - r ^ M) / (1 - r ^ M) ∧ tail p b - (r ^ b - r ^ M) / (1 - r ^ M) ≤ up * r ^ b

theorem tail_nonneg (p : PMF ℕ) (y : ℕ) : 0 ≤ tail p y := ENNReal.toReal_nonneg
theorem tail_le_one (p : PMF ℕ) (y : ℕ) : tail p y ≤ 1 := MoulinCores.Threshold.chance_real_le_one p _
theorem tail_zero (p : PMF ℕ) : tail p 0 = 1 := by
  rw [tail, (p.toOuterMeasure_apply_eq_one_iff {x | 0 ≤ x}).2 fun x _ => Nat.zero_le x, ENNReal.toReal_one]

theorem from_succ {n : ℕ} (d : PMF (Fin (n + 1))) (a : Fin (n + 1)) : from' d a = from' d (a + 1) + (d a).toReal := by
  have : (univ.filter fun j : Fin (n + 1) => a.val ≤ j.val) = insert a (univ.filter fun j : Fin (n + 1) => a.val + 1 ≤ j.val) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [from', this, sum_insert (by simp), add_comm, from']

theorem tail_atop {n M : ℕ} {p : PMF ℕ} (hp : ∀ x ∈ p.support, x < M) (d : PMF (Fin (n + 1))) (a : Fin (n + 1)) {b : ℕ} (hb : b < M) :
    tail (atop p M d) (M * a + b) = from' d (a + 1) + (d a).toReal * tail p b := by
  have swap : atop p M d = d.bind fun j => p.map fun x => x + M * j.val := PMF.bind_comm p d fun x j => PMF.pure (x + M * j.val)
  have one (j : Fin (n + 1)) : ((p.map fun x => x + M * j.val).toOuterMeasure {x | M * a + b ≤ x}).toReal =
      if a.val + 1 ≤ j.val then 1 else if j = a then tail p b else 0 := by
    rw [PMF.toOuterMeasure_map_apply]
    split_ifs with h h'
    · rw [(p.toOuterMeasure_apply_eq_one_iff _).2 fun x _ => ?_, ENNReal.toReal_one]
      show M * a + b ≤ x + M * j
      nlinarith [Nat.mul_le_mul_left M h]
    · subst h'; rw [tail]; congr 2; ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq]; omega
    · rw [(p.toOuterMeasure_apply_eq_zero_iff _).2 (Set.disjoint_left.2 fun x hx e => ?_), ENNReal.toReal_zero]
      have : j.val + 1 ≤ a.val := by have : j.val ≠ a.val := fun e => h' (Fin.ext e); omega
      have e : M * a + b ≤ x + M * j := e
      nlinarith [Nat.mul_le_mul_left M this, hp x hx]
  rw [tail, swap, PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    ((MoulinCores.Threshold.chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne]
  simp only [ENNReal.toReal_mul, one]
  have last : (d a).toReal * tail p b = ∑ j, if j = a then (d j).toReal * tail p b else 0 := by simp
  rw [from', sum_filter, last, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h h' h' <;> simp_all

theorem atop_lt {n M : ℕ} {p : PMF ℕ} (hp : ∀ x ∈ p.support, x < M) (d : PMF (Fin (n + 1))) : ∀ x ∈ (atop p M d).support, x < M * (n + 1) := by
  intro x hx
  simp only [atop, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, j, -, rfl⟩ := hx
  nlinarith [hp y hy, Nat.mul_le_mul_left M (Nat.succ_le_of_lt j.2)]

/-- The masses of the digits from `a` on are those of a geometric number that is cut at the mass `z`, within `D` and `U`. -/
def Fits {n : ℕ} (d : PMF (Fin (n + 1))) (R z D U : ℝ) (a : ℕ) : Prop :=
  -(D * R ^ (a + 1)) ≤ from' d a - (R ^ a - z) / (1 - z) ∧ from' d a - (R ^ a - z) / (1 - z) ≤ U * R ^ (a + 1)

/-- One more digit, at one point. -/
theorem Near.at {r dn up z D U c : ℝ} {n M : ℕ} {p : PMF ℕ} (h : Near r M p dn up) (r0 : 0 < r) (r1 : r < 1) (z1 : z < 1) (hM : 0 < M)
    (h0 : 0 ≤ dn ∧ 0 ≤ up ∧ 0 ≤ D ∧ 0 ≤ U) (hc : (1 - r ^ M) / (1 - z) ≤ c) (d : PMF (Fin (n + 1))) (a : Fin (n + 1))
    (f : Fits d (r ^ M) z D U a) (f' : Fits d (r ^ M) z D U (a + 1)) {b : ℕ} (hb : b < M) :
    -((D + c * dn) * r ^ (M * a + b)) ≤ tail (atop p M d) (M * a + b) - (r ^ (M * a + b) - z) / (1 - z) ∧
      tail (atop p M d) (M * a + b) - (r ^ (M * a + b) - z) / (1 - z) ≤ (U + c * up) * r ^ (M * a + b) := by
  obtain ⟨e1, e2⟩ := h.2 b hb
  have t0 := tail_nonneg p b; have t1 := tail_le_one p b
  have R0 : 0 < r ^ M := pow_pos r0 _
  have R1 : r ^ M < 1 := pow_lt_one₀ r0.le r1 hM.ne'
  have s0 : 0 < r ^ b := pow_pos r0 _
  have s1 : r ^ M ≤ r ^ b := pow_le_pow_of_le_one r0.le r1.le hb.le
  rw [tail_atop h.1 d a hb, pow_add, pow_mul]
  simp only [Fits, from_succ d a, pow_succ] at f f'
  generalize r ^ M = R at *
  have A0 : 0 < R ^ a.val := pow_pos R0 _
  generalize R ^ a.val = A at *
  generalize r ^ b = s at *
  generalize tail p b = t at *
  generalize from' d (a + 1) = F at *
  generalize (d a).toReal = m at *
  have k0 : 0 < (1 - R) / (1 - z) := div_pos (by linarith) (by linarith)
  have i1 : (A * s - z) / (1 - z) = (A * R - z) / (1 - z) + (1 - R) / (1 - z) * A * ((s - R) / (1 - R)) := by
    have : 1 - R ≠ 0 := by linarith
    have : 1 - z ≠ 0 := by linarith
    field_simp; ring
  have i2 : (A - z) / (1 - z) = (A * R - z) / (1 - z) + (1 - R) / (1 - z) * A := by ring
  rw [i1]; rw [i2] at f
  generalize (A * R - z) / (1 - z) = G at *
  generalize (s - R) / (1 - R) = t' at *
  generalize (1 - R) / (1 - z) = k at *
  have AR : A * R ≤ A * s := mul_le_mul_of_nonneg_left s1 A0.le
  have ARR : A * R * R ≤ A * s := (mul_le_of_le_one_right (by positivity) R1.le).trans AR
  have kA : k * A ≤ c * A := mul_le_mul_of_nonneg_right hc A0.le
  have kA0 : 0 ≤ k * A := by positivity
  have split : F + m * t - (G + k * A * t') = (1 - t) * (F - G) + t * (F + m - (G + k * A)) + k * A * (t - t') := by ring
  obtain ⟨d0, u0, D0, U0⟩ := h0
  rw [split]
  constructor
  · have a1 : -(D * (A * s)) ≤ F - G := le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ARR D0)) f'.1
    have a2 : -(D * (A * s)) ≤ F + m - (G + k * A) := le_trans (neg_le_neg (mul_le_mul_of_nonneg_left AR D0)) f.1
    have a3 := mul_le_mul_of_nonneg_left e1 kA0
    have a4 := mul_le_mul_of_nonneg_right kA (mul_nonneg d0 s0.le)
    nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left a2 t0]
  · have a1 : F - G ≤ U * (A * s) := f'.2.trans (mul_le_mul_of_nonneg_left ARR U0)
    have a2 : F + m - (G + k * A) ≤ U * (A * s) := f.2.trans (mul_le_mul_of_nonneg_left AR U0)
    have a3 := mul_le_mul_of_nonneg_left e2 kA0
    have a4 := mul_le_mul_of_nonneg_right kA (mul_nonneg u0 s0.le)
    nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left a2 t0]

/-- One more digit of a cut geometric number. -/
theorem Near.digit {r dn up D U c : ℝ} {n M : ℕ} {p : PMF ℕ} (h : Near r M p dn up) (r0 : 0 < r) (r1 : r < 1) (hM : 0 < M)
    (h0 : 0 ≤ dn ∧ 0 ≤ up ∧ 0 ≤ D ∧ 0 ≤ U) (hc : (1 - r ^ M) / (1 - (r ^ M) ^ (n + 1)) ≤ c) (d : PMF (Fin (n + 1)))
    (f : ∀ a ≤ n + 1, Fits d (r ^ M) ((r ^ M) ^ (n + 1)) D U a) : Near r (M * (n + 1)) (atop p M d) (D + c * dn) (U + c * up) := by
  refine ⟨atop_lt h.1 d, fun y hy => ?_⟩
  have ha : y / M < n + 1 := Nat.div_lt_of_lt_mul hy
  have := h.at r0 r1 (pow_lt_one₀ (pow_pos r0 _).le (pow_lt_one₀ r0.le r1 hM.ne') n.succ_ne_zero) hM h0 hc d ⟨_, ha⟩ (f _ ha.le) (f _ ha)
    (Nat.mod_lt y hM)
  rwa [Nat.div_add_mod, ← pow_mul] at this

/-- The top part, whose last value holds the whole tail. -/
theorem Near.top {r dn up D U c : ℝ} {n M : ℕ} {p : PMF ℕ} (h : Near r M p dn up) (r0 : 0 < r) (r1 : r < 1) (hM : 0 < M)
    (h0 : 0 ≤ dn ∧ 0 ≤ up ∧ 0 ≤ D ∧ 0 ≤ U) (hc : 1 - r ^ M ≤ c) (d : PMF (Fin (n + 1))) (f : ∀ a ≤ n, Fits d (r ^ M) 0 D U a) {y : ℕ}
    (hy : y ≤ M * n) : -(D + c * dn) ≤ tail (atop p M d) y / r ^ y - 1 ∧ tail (atop p M d) y / r ^ y - 1 ≤ U + c * up := by
  have ry : 0 < r ^ y := pow_pos r0 _
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (pow_le_one₀ r0.le r1.le)) hc
  suffices -((D + c * dn) * r ^ y) ≤ tail (atop p M d) y - r ^ y ∧ tail (atop p M d) y - r ^ y ≤ (U + c * up) * r ^ y by
    rw [le_sub_iff_add_le, le_div_iff₀ ry, sub_le_iff_le_add, div_le_iff₀ ry]; constructor <;> linarith [this.1, this.2]
  rcases hy.lt_or_eq with hy | rfl
  · have ha : y / M < n := Nat.div_lt_of_lt_mul hy
    have := h.at r0 r1 zero_lt_one hM h0 (by simpa using hc) d ⟨y / M, by omega⟩ (f _ ha.le) (f _ ha) (Nat.mod_lt y hM)
    simpa only [Nat.div_add_mod, sub_zero, div_one] using this
  · have e := tail_atop h.1 d (Fin.last n) hM
    rw [tail_zero, mul_one, ← from_succ, add_zero, Fin.val_last] at e
    obtain ⟨f1, f2⟩ := f n le_rfl
    rw [sub_zero, sub_zero, div_one, pow_succ, ← pow_mul] at f1 f2
    have s : r ^ (M * n) * r ^ M ≤ r ^ (M * n) := mul_le_of_le_one_right ry.le (pow_le_one₀ r0.le r1.le)
    obtain ⟨d0, u0, D0, U0⟩ := h0
    rw [e]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left s D0, mul_le_mul_of_nonneg_left s U0, mul_nonneg (mul_nonneg c0 d0) ry.le,
      mul_nonneg (mul_nonneg c0 u0) ry.le]

theorem near_zero {r : ℝ} (r1 : r < 1) : Near r 1 (PMF.pure 0) 0 0 := by
  refine ⟨fun x hx => by simp_all, fun b hb => ?_⟩
  obtain rfl : b = 0 := by omega
  rw [tail_zero, pow_zero, pow_one, div_self (by linarith)]; simp

end MoulinTables.Coin
