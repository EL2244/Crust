import NistP.Scalar.CombGeneral
import NistP.Spec.Params

/-!
# Steps that add the accumulator twice

A comb has teeth `v < U`.  Tooth `v` serves `c v` columns and sits at bit position
`c 0 + … + c (v - 1)`, and `e v i = ±1` is the sign of the bit position `i` places above it.  The columns are
taken from the top, so `acc j` is the accumulator once column `j` is in, and `acc 0` is the recoded scalar.
Lanes that share their tables are the columns of a comb with `c v = W` for all `v`.
-/
namespace NistP

open Finset

private theorem abs_sum_lt {d w : ℕ → ℤ} (hw : ∀ v, 0 < w v) {U : ℕ}
    (h : ∀ v < U, (|d v| + 1) * w v ≤ w (v + 1)) : |∑ v ∈ range U, d v * w v| < w U := by
  induction U with
  | zero => simpa using hw 0
  | succ U ih =>
    have h1 := ih fun v hv => h v (by omega)
    have h2 := h U (by omega)
    have h3 := abs_add_le (∑ v ∈ range U, d v * w v) (d U * w U)
    rw [abs_mul, abs_of_pos (hw U)] at h3
    rw [sum_range_succ]; linarith

private theorem sum_ne_zero {d w : ℕ → ℤ} (hw : ∀ v, 0 < w v) {U : ℕ}
    (h : ∀ v < U, (|d v| + 1) * w v ≤ w (v + 1)) {q : ℕ} (hq : q < U) (h0 : d q ≠ 0) :
    ∑ v ∈ range U, d v * w v ≠ 0 := by
  induction U with
  | zero => omega
  | succ U ih =>
    rw [sum_range_succ]
    by_cases hU : d U = 0
    · rw [hU, zero_mul, add_zero]
      exact ih (fun v hv => h v (by omega)) (by rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl <;> simp_all)
    · intro e
      have h1 := abs_sum_lt hw fun v (hv : v < U) => h v (by omega)
      rw [eq_neg_of_add_eq_zero_left e, abs_neg, abs_mul, abs_of_pos (hw U)] at h1
      have := Int.one_le_abs hU
      nlinarith [hw U]

/-- The teeth, the number of columns of each, and the signs. -/
structure Signed where
  U : ℕ
  c : ℕ → ℕ
  e : ℕ → ℕ → ℤ
  sign : ∀ v i, e v i = 1 ∨ e v i = -1

namespace Signed

variable (C : Signed)

/-- The weight of tooth `v`. -/
def w (v : ℕ) : ℤ := 2 ^ ∑ u ∈ range v, C.c u

/-- The coefficient of tooth `v` in column `j`: a sign, or `0` above the columns of that tooth. -/
def at_ (v j : ℕ) : ℤ := if j < C.c v then C.e v j else 0

/-- The coefficient of tooth `v` in the accumulator once column `j` is in. -/
def coef (v j : ℕ) : ℤ := ∑ i ∈ range (C.c v - j), C.e v (j + i) * 2 ^ i

/-- The accumulator once column `j` is in. -/
def acc (j : ℕ) : ℤ := ∑ v ∈ range C.U, C.coef v j * C.w v

/-- The sum of the entries of column `j` over the teeth with the property `p`. -/
def part (p : ℕ → Bool) (j : ℕ) : ℤ := ∑ v ∈ range C.U, (if p v then C.at_ v j else 0) * C.w v

private theorem w_pos (v : ℕ) : 0 < C.w v := by unfold w; positivity

private theorem w_succ (v : ℕ) : C.w (v + 1) = 2 ^ C.c v * C.w v := by
  unfold w; rw [sum_range_succ, pow_add, mul_comm]

private theorem abs_e (v i : ℕ) : |C.e v i| = 1 := by rcases C.sign v i with h | h <;> simp [h]

private theorem coef_succ (v j : ℕ) : C.coef v j = 2 * C.coef v (j + 1) + C.at_ v j := by
  unfold coef at_
  split_ifs with h
  · rw [show C.c v - j = C.c v - (j + 1) + 1 by omega, sum_range_succ', mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]; ring
    · simp
  · rw [show C.c v - j = 0 by omega, show C.c v - (j + 1) = 0 by omega]; simp

private theorem abs_coef (v j : ℕ) : |C.coef v j| < 2 ^ (C.c v - j) :=
  abs_sum_lt (w := fun i => 2 ^ i) (fun _ => by positivity) fun i _ => by rw [C.abs_e]; ring_nf; rfl

private theorem coef_odd {v j : ℕ} (h : j < C.c v) : C.coef v j % 2 = 1 := by
  rw [coef_succ, at_, ite_eq_left h]; rcases C.sign v j with h | h <;> omega

private theorem abs_at (v j : ℕ) : |C.at_ v j| ≤ 1 := by
  unfold at_; split_ifs
  · exact (C.abs_e v j).le
  · simp

/-- A coefficient of the accumulator before column `j`, plus a sign of column `j`, is at most half the ratio of
the weights of neighbouring teeth. -/
private theorem small (v j : ℕ) {x : ℤ} (hx : |x| ≤ |C.at_ v j|) :
    2 * (|C.coef v (j + 1)| + |x|) ≤ 2 ^ C.c v := by
  have h1 := C.abs_coef v (j + 1)
  have h2 := C.abs_at v j
  by_cases h : j < C.c v
  · have h3 : (2 : ℤ) ^ (C.c v - (j + 1) + 1) ≤ 2 ^ C.c v := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h3; linarith
  · rw [show C.c v - (j + 1) = 0 by omega, pow_zero] at h1
    rw [at_, ite_eq_right h, abs_zero] at hx
    have : (0 : ℤ) < 2 ^ C.c v := by positivity
    linarith [abs_nonneg (C.coef v (j + 1))]

private theorem fits {v : ℕ} {d : ℤ} (h : 2 * |d| ≤ 2 ^ C.c v) : (|d| + 1) * C.w v ≤ C.w (v + 1) := by
  rw [w_succ]
  refine mul_le_mul_of_nonneg_right ?_ (C.w_pos v).le
  have : (0 : ℤ) < 2 ^ C.c v := by positivity
  omega

private theorem fits_coef (v j : ℕ) : (|C.coef v j| + 1) * C.w v ≤ C.w (v + 1) := by
  rw [w_succ]
  refine mul_le_mul_of_nonneg_right ?_ (C.w_pos v).le
  have h1 := C.abs_coef v j
  have h3 : (2 : ℤ) ^ (C.c v - j) ≤ 2 ^ C.c v := pow_le_pow_right₀ (by norm_num) (by omega)
  omega

private theorem abs_if (p : ℕ → Bool) (v j : ℕ) : |if p v then C.at_ v j else 0| ≤ |C.at_ v j| := by
  split_ifs <;> simp

private theorem at_ne {v j : ℕ} (h : j < C.c v) : C.at_ v j ≠ 0 := by
  rw [at_, ite_eq_left h]; rcases C.sign v j with h | h <;> omega

/-- STATUS: Horner's rule: twice the accumulator plus both parts of column `j` is the next accumulator. -/
theorem acc_succ (p : ℕ → Bool) (j : ℕ) :
    C.acc j = 2 * C.acc (j + 1) + C.part p j + C.part (fun v => !p v) j := by
  unfold acc part
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [C.coef_succ v j]; cases h : p v <;> simp [h] <;> ring

private theorem acc_ne {j q : ℕ} (hq : q < C.U) (h : j < C.c q) : C.acc j ≠ 0 :=
  sum_ne_zero C.w_pos (fun v _ => C.fits_coef v j) hq (by have := C.coef_odd h; omega)

private theorem part_ne {p : ℕ → Bool} {j q : ℕ} (hq : q < C.U) (hp : p q) (h : j < C.c q) :
    C.part p j ≠ 0 :=
  sum_ne_zero C.w_pos (fun v _ => C.fits (by
    have := C.small v j (C.abs_if p v j); have := abs_nonneg (C.coef v (j + 1)); omega)) hq
    (by simpa [hp] using C.at_ne h)

private theorem apart {p : ℕ → Bool} {j q : ℕ} (hq : q < C.U) (hp : p q = false) (h : j + 1 < C.c q)
    {s : ℤ} (hs : s = 1 ∨ s = -1) : C.acc (j + 1) ≠ s * C.part p j := by
  rw [← sub_ne_zero, acc, part, mul_sum, ← sum_sub_distrib]
  simp only [← mul_assoc, ← sub_mul]
  refine sum_ne_zero C.w_pos (fun v _ => C.fits ?_) hq ?_
  · have h1 := C.small v j (C.abs_if p v j)
    have h2 := abs_sub (C.coef v (j + 1)) (s * if p v then C.at_ v j else 0)
    rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul] at h2
    omega
  · have := C.coef_odd h
    simp only [hp, Bool.false_eq_true, ite_false, mul_zero, sub_zero]; omega

/-- STATUS: The step `(R + A) + (R + B)`.  Let `A` take the teeth with the property `p` and `B` the others, and
let `R` already hold an entry at a tooth of each kind.  If `|R| + |A|`, `|R| + |B|`, `|A| + |B|` and the size of
the result are below `n`, none of the three additions is exceptional, whatever the signs. -/
theorem column_step {n j a b : ℕ} (p : ℕ → Bool) (ha : a < C.U) (hb : b < C.U) (pa : p a = true)
    (pb : p b = false) (ca : j + 1 < C.c a) (cb : j + 1 < C.c b) {R A B : ℤ} (hR : R = C.acc (j + 1))
    (hA : A = C.part p j) (hB : B = C.part (fun v => !p v) j) (h₁ : |R| + |A| < n) (h₂ : |R| + |B| < n)
    (h₃ : |A| + |B| < n) (h₄ : |C.acc j| < n) :
    AddOkZ n R A ∧ AddOkZ n R B ∧ AddOkZ n (R + A) (R + B) ∧ R + A + (R + B) = C.acc j := by
  have r0 : R ≠ 0 := hR ▸ C.acc_ne ha ca
  have o₁ : AddOkZ n R A := addOkZ_of_small r0 (hA ▸ C.part_ne ha pa (by omega))
    (by simpa [hR, hA] using C.apart hb pb cb (.inl rfl))
    (by simpa [hR, hA] using C.apart hb pb cb (.inr rfl)) h₁
  have o₂ : AddOkZ n R B := addOkZ_of_small r0 (hB ▸ C.part_ne hb (by simp [pb]) (by omega))
    (by simpa [hR, hB] using C.apart (p := fun v => !p v) ha (by simp [pa]) ca (.inl rfl))
    (by simpa [hR, hB] using C.apart (p := fun v => !p v) ha (by simp [pa]) ca (.inr rfl)) h₂
  have e : R + A + (R + B) = C.acc j := by rw [C.acc_succ p j, hR, hA, hB]; ring
  have ne : A - B ≠ 0 := by
    rw [hA, hB, part, part, ← sum_sub_distrib]
    simp only [← sub_mul]
    refine sum_ne_zero C.w_pos (fun v _ => C.fits ?_) ha (by simpa [pa] using C.at_ne (by omega))
    have := C.small v j (le_refl |C.at_ v j|)
    have := abs_nonneg (C.coef v (j + 1))
    cases p v <;> simp <;> omega
  refine ⟨o₁, o₂, ⟨o₁.2.2.2, o₂.2.2.2, ?_, ?_⟩, e⟩
  · rw [show R + A - (R + B) = A - B by ring]
    exact nzMod_of_abs_lt ne (lt_of_le_of_lt (abs_sub _ _) h₃)
  · rw [e]; exact nzMod_of_abs_lt (C.acc_ne ha (by omega)) h₄

/-! ## Lanes that share their tables -/

/-- The sum of lane `j`. -/
def lane (j : ℕ) : ℤ := C.part (fun _ => true) j

/-- STATUS: Horner's rule over the lanes. -/
theorem acc_lane (j : ℕ) : C.acc j = 2 * C.acc (j + 1) + C.lane j := by
  rw [C.acc_succ (fun _ => true) j]; simp [part, lane]

variable {C} {W m n j : ℕ}

private theorem w_eq (hc : ∀ v, C.c v = W) (v : ℕ) : C.w v = (2 ^ W) ^ v := by
  simp [w, hc, ← pow_mul, mul_comm]

private theorem lane_eq (j : ℕ) : C.lane j = ∑ v ∈ range C.U, C.at_ v j * C.w v := by simp [lane, part]

private theorem diff_eq (j : ℕ) :
    C.acc (j + 1) - C.lane j = ∑ v ∈ range C.U, (C.coef v (j + 1) - C.at_ v j) * C.w v := by
  rw [lane_eq, acc, ← sum_sub_distrib]; simp only [← sub_mul]

private theorem diff_small (v j : ℕ) : 2 * |C.coef v (j + 1) - C.at_ v j| ≤ 2 ^ C.c v := by
  have := C.small v j (le_refl |C.at_ v j|)
  have := abs_sub (C.coef v (j + 1)) (C.at_ v j)
  omega

private theorem odd_sum (hc : ∀ v, C.c v = W) (hW : 0 < W) {d : ℕ → ℤ} (hd : d 0 % 2 = 1) :
    (∑ v ∈ range (m + 1), d v * C.w v) % 2 = 1 := by
  rw [sum_range_succ']
  have : (2 : ℤ) ∣ ∑ v ∈ range m, d (v + 1) * C.w (v + 1) := dvd_sum fun v _ => by
    rw [C.w_succ, hc]; exact ((dvd_pow_self 2 hW.ne').mul_right _).mul_left _
  have h0 : C.w 0 = 1 := by simp [w]
  rw [h0]; omega

/-- Twice the terms below the top tooth stay below the weight of the top tooth. -/
private theorem low_half {d : ℕ → ℤ} (hd : ∀ v, 2 * |d v| < 2 ^ C.c v) :
    2 * |∑ v ∈ range m, d v * C.w v| < C.w m := by
  have := abs_sum_lt (d := fun v => 2 * d v) C.w_pos (U := m) fun v _ => by
    rw [C.w_succ, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_right (hd v) (C.w_pos v).le
  simp only [mul_assoc] at this
  rwa [← mul_sum, abs_mul, abs_two] at this

private theorem top_coef (hc : ∀ v, C.c v = W) (hU : C.U = m + 1) (hW : 0 < W)
    (hK : |C.acc 0| < 2 * (2 ^ W) ^ m) : ∀ j < W, C.coef m j = C.coef m 0 ∧ |C.coef m 0| = 1 := by
  have h0 : |C.coef m 0| = 1 := by
    have h1 := abs_sum_lt C.w_pos (U := m) fun v _ => C.fits_coef v 0
    have h2 := C.coef_odd (v := m) (j := 0) (by rw [hc]; exact hW)
    rw [acc, hU, sum_range_succ, ← w_eq hc, abs_lt] at hK
    rw [abs_lt] at h1
    have hp := C.w_pos m
    have : C.coef m 0 < 3 := by nlinarith
    have : -3 < C.coef m 0 := by nlinarith
    rw [abs_eq (by norm_num)]; omega
  intro j
  induction j with
  | zero => exact fun _ => ⟨rfl, h0⟩
  | succ j ih =>
    intro hj
    have h1 := C.coef_succ m j
    have h2 := C.coef_odd (v := m) (j := j + 1) (by rw [hc]; exact hj)
    have h3 := abs_le.1 (C.abs_at m j)
    have h4 := (ih (by omega)).1
    have h5 := (abs_eq (by norm_num)).1 h0
    exact ⟨by omega, h0⟩

/-- STATUS: Spare bit positions.  Take `W` lanes of `m + 1` teeth and an odd `n` with
`3 * 2 ^ (W m) ≤ 2 n` and `n ≤ 2 * 2 ^ (W m)`.  If the recoded scalar is below `n` in size, then at every step
`2 R + A` of the final combination `R`, `A`, `R - A` and `2 R + A` are nonzero modulo `n`. -/
theorem spare_lanes (hc : ∀ v, C.c v = W) (hU : C.U = m + 1) (hn : n % 2 = 1)
    (h₁ : 3 * (2 ^ W) ^ m ≤ 2 * n) (h₂ : n ≤ 2 * (2 ^ W) ^ m) (hK : |C.acc 0| < n) (hj : j + 1 < W) :
    NzMod n (C.acc (j + 1)) ∧ NzMod n (C.lane j) ∧ NzMod n (C.acc (j + 1) - C.lane j) ∧
      NzMod n (2 * C.acc (j + 1) + C.lane j) := by
  have h₁' : 3 * C.w m ≤ 2 * n := by rw [w_eq hc]; exact_mod_cast h₁
  have top := top_coef hc hU (by omega) (hK.trans_le (by exact_mod_cast h₂))
  have hp := C.w_pos m
  have size : ∀ {d : ℕ → ℤ}, (∀ v, 2 * |d v| < 2 ^ C.c v) → |d m| = 1 →
      |∑ v ∈ range (m + 1), d v * C.w v| < n := fun {d} hd h1 => by
    have h2 := low_half (C := C) (m := m) hd
    have h3 := abs_add_le (∑ v ∈ range m, d v * C.w v) (d m * C.w m)
    rw [abs_mul, h1, abs_of_pos hp] at h3
    rw [sum_range_succ]; omega
  have odd_acc : ∀ i < W, C.acc i % 2 = 1 := fun i hi => by
    rw [acc, hU]; exact odd_sum hc (by omega) (C.coef_odd (by rw [hc]; exact hi))
  have hacc : ∀ i, i + 1 < W → NzMod n (C.acc (i + 1)) := fun i hi => by
    refine nzMod_of_abs_lt (by have := odd_acc _ hi; omega) ?_
    rw [acc, hU]
    refine size (fun v => ?_) (by rw [(top _ hi).1, (top _ hi).2])
    have := C.small v i (le_refl |C.at_ v i|)
    have := Int.one_le_abs (C.at_ne (v := v) (j := i) (by rw [hc]; omega))
    omega
  have odd_lane : C.lane j % 2 = 1 := by have := C.acc_lane j; have := odd_acc j (by omega); omega
  refine ⟨hacc j hj, ?_, ?_, ?_⟩
  · refine nzMod_of_abs_lt (by omega) ?_
    rw [lane_eq, hU]
    refine size (fun v => ?_) (by rw [at_, ite_eq_left (by rw [hc]; omega), C.abs_e])
    have := C.abs_at v j
    have : (2 : ℤ) ^ 2 ≤ 2 ^ C.c v := pow_le_pow_right₀ (by norm_num) (by rw [hc]; omega)
    omega
  · have h2 := abs_lt.1 (abs_sum_lt C.w_pos (U := m) fun v _ => C.fits (diff_small v j))
    have h3 : C.coef m (j + 1) - C.at_ m j = 2 * C.coef m 0 := by
      have := C.coef_succ m j
      have := (top j (by omega)).1
      have := (top _ hj).1
      omega
    have h4 := diff_eq (C := C) j
    rw [hU, sum_range_succ, h3] at h4
    obtain ⟨x, hx⟩ : ∃ x, C.acc (j + 1) - C.lane j = 2 ^ 1 * x :=
      ⟨(C.acc (j + 1) - C.lane j) / 2, by have := odd_acc _ hj; omega⟩
    rw [hx] at h4 ⊢
    refine (nzMod_of_abs_lt ?_ ?_).two_pow_mul hn 1
    · rintro rfl
      rcases (abs_eq (by norm_num)).1 (top _ hj).2 with h | h <;> rw [h] at h4 <;> omega
    · rw [abs_lt]
      rcases (abs_eq (by norm_num)).1 (top _ hj).2 with h | h <;> rw [h] at h4 <;> omega
  · rw [← C.acc_lane]
    rcases j with _ | j
    · exact nzMod_of_abs_lt (by have := odd_acc 0 (by omega); omega) hK
    · exact hacc j (by omega)

/-- STATUS: An offset.  Take `W` lanes of `m + 1` teeth, with `2 ^ (W - 1)` added to the top lane and taken from
each other lane, and `(2 ^ (W - 1) + 1) * 2 ^ (W m) + 2 ^ W ≤ n`.  If the final sum is nonzero modulo `n`, then at
every step `2 R + A` of the final combination `R`, `A`, `R - A` and `2 R + A` are nonzero modulo `n`, whatever
the signs. -/
theorem offset_lanes (hc : ∀ v, C.c v = W) (hU : C.U = m + 1)
    (h₁ : (2 ^ (W - 1) + 1) * (2 ^ W) ^ m + 2 ^ W ≤ n) (hK : NzMod n (C.acc 0 + 2 ^ (W - 1)))
    (hj : j + 1 < W) {R A : ℤ} (hR : R = C.acc (j + 1) + 2 ^ (W - 1)) (hA : A = C.lane j - 2 ^ (W - 1)) :
    NzMod n R ∧ NzMod n A ∧ NzMod n (R - A) ∧ NzMod n (2 * R + A) ∧
      2 * R + A = C.acc j + 2 ^ (W - 1) := by
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 2 := ⟨W - 2, by omega⟩
  have e₁ : (2 : ℤ) ^ (V + 2 - 1) = 2 * 2 ^ V := by rw [show V + 2 - 1 = V + 1 by omega]; ring
  have e₂ : (2 : ℤ) ^ (V + 2) = 4 * 2 ^ V := by ring
  have hV : (0 : ℤ) < 2 ^ V := by positivity
  have h₁' : (2 * 2 ^ V + 1) * C.w m + 4 * 2 ^ V ≤ n := by
    rw [w_eq hc, ← e₁, ← e₂]; exact_mod_cast h₁
  have hp := C.w_pos m
  have size : ∀ {d : ℕ → ℤ}, (∀ v, 2 * |d v| ≤ 2 ^ C.c v) →
      |∑ v ∈ range (m + 1), d v * C.w v| + 4 * 2 ^ V < n := fun {d} hd => by
    have h2 := abs_sum_lt C.w_pos (U := m) fun v _ => C.fits (hd v)
    have h3 := abs_add_le (∑ v ∈ range m, d v * C.w v) (d m * C.w m)
    have h4 := hd m
    rw [hc, e₂] at h4
    rw [abs_mul, abs_of_pos hp] at h3
    rw [sum_range_succ]; nlinarith
  have odd_acc : ∀ i < V + 2, C.acc i % 2 = 1 := fun i hi => by
    rw [acc, hU]; exact odd_sum hc (by omega) (C.coef_odd (by rw [hc]; exact hi))
  have hacc : ∀ i, i + 1 < V + 2 → NzMod n (C.acc (i + 1) + 2 * 2 ^ V) := fun i hi => by
    have h1 := odd_acc _ hi
    have h2 := size (d := fun v => C.coef v (i + 1)) fun v => by
      have := C.small v i (le_refl |C.at_ v i|); have := abs_nonneg (C.at_ v i); omega
    rw [← hU, ← acc] at h2
    exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; have := le_abs_self (C.acc (i + 1)); have := neg_abs_le (C.acc (i + 1)); omega)
  have hl := C.acc_lane j
  rw [e₁] at hK hR hA ⊢
  have e : 2 * R + A = C.acc j + 2 * 2 ^ V := by omega
  refine ⟨hR ▸ hacc j hj, ?_, ?_, ?_, e⟩
  · have h1 := odd_acc j (by omega)
    have h2 := size (d := fun v => C.at_ v j) fun v => by
      have := C.small v j (le_refl |C.at_ v j|); have := abs_nonneg (C.coef v (j + 1)); omega
    rw [← hU, ← lane_eq] at h2
    exact nzMod_of_abs_lt (by omega) (by rw [abs_lt]; have := le_abs_self (C.lane j); have := neg_abs_le (C.lane j); omega)
  · have h2 := size fun v => diff_small (C := C) v j
    have h3 := offset_join (W := V + 2) (U := C.U) (d := fun v => C.coef v (j + 1) - C.at_ v j)
      (fun v => by
        have := C.coef_odd (v := v) (j := j + 1) (by rw [hc]; exact hj)
        rw [at_, ite_eq_left (by rw [hc]; omega)]
        rcases C.sign v j with h | h <;> omega)
      (by have := diff_small (C := C) 0 j; rw [hc] at this; omega)
    simp only [← w_eq hc] at h3
    rw [← hU] at h2
    rw [← diff_eq] at h2 h3
    exact nzMod_of_abs_lt (by omega) (by
      rw [abs_lt]; have := le_abs_self (C.acc (j + 1) - C.lane j)
      have := neg_abs_le (C.acc (j + 1) - C.lane j); omega)
  · rw [e]
    rcases j with _ | j
    · exact hK
    · exact hacc j (by omega)

end Signed

/-- STATUS: The step `4 R + T` as a doubling and then `(2 R + T) + 2 R`: for odd `T` and nonzero `R` nothing is
exceptional while `2 |R| + |T|` and the size of the result are below `n`. -/
theorem quad_step {n : ℕ} {R T : ℤ} (hR : R ≠ 0) (hT : T % 2 = 1) (h₁ : 2 * |R| + |T| < n)
    (h₂ : |4 * R + T| < n) : DblAddOkZ n (2 * R) T :=
  ⟨addOkZ_of_small (by omega) (by omega) (by omega) (by omega) (by rwa [abs_mul, abs_two]),
    nzMod_of_abs_lt (by omega) (by rwa [show 2 * (2 * R) + T = 4 * R + T by ring])⟩

set_option exponentiation.threshold 600 in
/-- STATUS: Eight lanes meet the size conditions: 66 teeth with spare bit positions on P-521, and 48 teeth
with the offset 128 on P-384. -/
theorem eight_lanes_fit :
    (params521.n % 2 = 1 ∧ 3 * (2 ^ 8) ^ 65 ≤ 2 * params521.n ∧ params521.n ≤ 2 * (2 ^ 8) ^ 65) ∧
      (2 ^ (8 - 1) + 1) * (2 ^ 8) ^ 47 + 2 ^ 8 ≤ params384.n := by
  decide +kernel

/-- The signs of the scalar `256 ^ 65 + … + 256 + 1` in eight lanes of 66 teeth. -/
private def ones : Signed := ⟨66, fun _ => 8, fun _ i => if i = 7 then 1 else -1, fun _ _ => by split_ifs <;> simp⟩

set_option exponentiation.threshold 600 in
/-- STATUS: For `K = 256 ^ 65 + … + 256 + 1`, which is below the order of P-521, the accumulator is the negative of
the next lane at each of the seven steps. -/
theorem eight_lanes_opposite : ones.acc 0 = ∑ v ∈ range 66, 256 ^ v ∧ |ones.acc 0| < params521.n ∧
    ∀ j < 7, ones.acc (j + 1) = -ones.lane j := by
  decide +kernel

/-- Four teeth with four, three, three and four columns, at the last step. -/
example : let C : Signed := ⟨4, fun v => if v = 1 ∨ v = 2 then 3 else 4, fun v i => if (v + i) % 3 = 0 then 1 else -1,
      fun _ _ => by split_ifs <;> simp⟩
    AddOkZ 16411 (C.acc 1) (C.part (· < 2) 0) :=
  (Signed.column_step (n := 16411) (a := 0) (b := 3) _ (· < 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)).1

end NistP
