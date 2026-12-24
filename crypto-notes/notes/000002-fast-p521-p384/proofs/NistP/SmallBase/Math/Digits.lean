import NistP.SmallBase.Math.Table
/-! # Integers: columns, digits, the accumulator -/
namespace NistP.SmallBase
open Finset

namespace Shape
variable (s : Shape)

/-- The number with the coefficients `a v` at the teeth. -/
def val : (ℕ → ℤ) →+ ℤ where
  toFun a := ∑ v ∈ range s.teeth, a v * 2 ^ s.tooth v
  map_zero' := by simp
  map_add' a b := by simp [add_mul, sum_add_distrib]

/-- The largest column. -/
def bound : ℕ := ∑ v ∈ range s.teeth, 2 ^ s.tooth v

/-- The signs of `u` in column `j` at the teeth from `lo` up to `hi`. -/
def seg (u lo hi j : ℕ) : ℕ → ℤ := fun v => if lo ≤ v ∧ v < hi then sg (u.testBit (s.columns * v + j)) else 0

theorem val_apply (a : ℕ → ℤ) : s.val a = ∑ v ∈ range s.teeth, a v * 2 ^ s.tooth v := rfl

variable {s}

theorem tooth_plain (h : s.shift = 0) (v) : s.tooth v = s.columns * v := by simp [tooth, h]
theorem val_plain (h : s.shift = 0) (a : ℕ → ℤ) : s.val a = ∑ v ∈ range s.teeth, a v * 2 ^ (s.columns * v) := by simp only [val_apply, tooth_plain h]
theorem val_shift (h : s.shift ≠ 0) {t} (e : s.teeth = t + 1) (a : ℕ → ℤ) : s.val a = ∑ v ∈ range t, a v * 2 ^ (s.columns * v) + a t * 2 ^ s.shift := by
  rw [val_apply, e, sum_range_succ, tooth, if_pos ⟨h, e.symm⟩, sum_congr rfl fun v hv => by rw [tooth, if_neg (by have := mem_range.1 hv; omega)]]

theorem abs_val_le {a : ℕ → ℤ} (h : ∀ v, |a v| ≤ 1) : |s.val a| ≤ s.bound := by
  rw [val_apply, bound]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ _)]
  exact mul_le_of_le_one_left (by positivity) (h v)

theorem radix (c : ℕ) : ∀ (t : ℕ) (a : ℕ → ℤ), (∀ v, |a v| < 2 ^ c) → ∑ v ∈ range t, a v * 2 ^ (c * v) = 0 → ∀ v < t, a v = 0
  | 0, _, _, _ => by simp
  | t + 1, a, h, e => by
    rw [sum_range_succ'] at e
    simp only [mul_add, mul_one, pow_add, ← mul_assoc, ← sum_mul, mul_zero, pow_zero] at e
    have h0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-∑ v ∈ range t, a (v + 1) * 2 ^ (c * v), by linear_combination e⟩ (h 0)
    rw [h0, add_zero, mul_eq_zero_iff_right (by positivity)] at e
    intro v hv
    match v with
    | 0 => exact h0
    | v + 1 => exact radix c t (fun v => a (v + 1)) (fun _ => h _) e v (by omega)

theorem val_ne_zero (p : s.shift = 0) {a : ℕ → ℤ} (h : ∀ v, |a v| < 2 ^ s.columns) {v : ℕ} (hv : v < s.teeth) (h0 : a v ≠ 0) : s.val a ≠ 0 :=
  fun e => h0 (radix _ _ a h (val_plain p a ▸ e) v hv)

/-- Without a shift, or with the one below the second tooth -/
def Shifted (s : Shape) : Prop := s.shift = 0 ∨ s.shift + 1 = s.columns ∧ 3 ≤ s.teeth
instance : Decidable s.Shifted := by unfold Shifted; infer_instance

theorem sum_add_single (c t w : ℕ) (hw : w < t) (a : ℕ → ℤ) (x : ℤ) : ∑ v ∈ range t, (a v + if v = w then x else 0) * 2 ^ (c * v) = ∑ v ∈ range t, a v * 2 ^ (c * v) + x * 2 ^ (c * w) := by
  simp [add_mul, sum_add_distrib, hw]

theorem val_unit (hc : 1 ≤ s.columns) (p : s.Shifted) {a : ℕ → ℤ} (h : ∀ v, |a v| ≤ 1) {v : ℕ} (hv : v < s.teeth) (h0 : a v ≠ 0) : s.val a ≠ 0 := by
  by_cases z : s.shift = 0
  · exact val_ne_zero z (fun v => (h v).trans_lt (one_lt_pow₀ (by decide) (by omega))) hv h0
  obtain ⟨c, t3⟩ := p.resolve_left z
  obtain ⟨t, e⟩ : ∃ t, s.teeth = t + 1 := ⟨s.teeth - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, s.shift = k + 1 := ⟨s.shift - 1, by omega⟩
  intro q
  have g : (0 : ℤ) < 2 ^ k := by positivity
  have b (v) := abs_le.1 (h v)
  have m : a t * 2 ^ s.shift = 0 ∧ a t = 0 ∨ a t * 2 ^ s.shift = 2 * 2 ^ k ∨ a t * 2 ^ s.shift = -(2 * 2 ^ k) := by
    rcases (show a t = 0 ∨ a t = 1 ∨ a t = -1 by have := b t; omega) with e | e | e <;> simp [e, hk, pow_succ']
  have r := radix s.columns t (fun v => a v + if v = 0 then a t * 2 ^ s.shift else 0) (fun v => by
    rw [show (2 : ℤ) ^ s.columns = 4 * 2 ^ k by rw [← c, hk]; ring, abs_lt]; have := b v; split <;> omega) (by rw [sum_add_single _ _ _ (by omega), mul_zero, pow_zero, mul_one, ← val_shift z e, q])
  have r0 := r 0 (by omega)
  have := b 0
  simp only [if_true] at r0
  rcases (show v = t ∨ v = 0 ∨ v < t ∧ v ≠ 0 by omega) with rfl | rfl | ⟨x, y⟩
  · omega
  · omega
  · exact h0 (by simpa [y] using r v x)

theorem val_parity (hc : 1 ≤ s.columns) (ht : 2 ≤ s.teeth) (a : ℕ → ℤ) : s.val a % 2 = a 0 % 2 := by
  obtain ⟨t, e⟩ : ∃ t, s.teeth = t + 1 := ⟨s.teeth - 1, by omega⟩
  rw [val_apply, e, sum_range_succ']
  have : 2 ∣ ∑ v ∈ range t, a (v + 1) * 2 ^ s.tooth (v + 1) :=
    dvd_sum fun v _ => (dvd_pow_self 2 (by unfold tooth; split; exacts [(‹_ ∧ _›).1, by positivity])).mul_left _
  simp only [show s.tooth 0 = 0 from if_neg (by omega), pow_zero, mul_one]; omega

theorem val_single {v : ℕ} (hv : v < s.teeth) : s.val (Pi.single v 1) = 2 ^ s.tooth v := by
  rw [val_apply, sum_eq_single v] <;> simp +contextual [Pi.single_apply, hv]

theorem first_mono {m k : ℕ} (h : m ≤ k) : s.first m ≤ s.first k := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem first_lt (h0 : 1 ≤ s.count) (h : s.count ≤ s.teeth) (m : ℕ) : s.first m < s.first (m + 1) := by
  have : (m * s.teeth + s.count) / s.count ≤ s.first (m + 1) := Nat.div_le_div_right (by rw [add_mul]; omega)
  rw [Nat.add_div_right _ h0] at this
  exact this

theorem first_count (h0 : 1 ≤ s.count) : s.first s.count = s.teeth := Nat.mul_div_cancel_left _ h0
theorem first_zero : s.first 0 = 0 := by simp [first]

theorem sum_seg (u j f : ℕ) : ∀ r : ℕ, ∑ m ∈ range r, s.seg u (s.first (f + m)) (s.first (f + m + 1)) j = s.seg u (s.first f) (s.first (f + r)) j
  | 0 => by funext v; simp [seg]
  | r + 1 => by
    rw [sum_range_succ, sum_seg u j f r]
    have h1 := first_mono (s := s) (show f ≤ f + r by omega)
    have h2 := first_mono (s := s) (show f + r ≤ f + r + 1 by omega)
    funext v
    simp only [seg, Pi.add_apply, ← add_assoc]
    split_ifs <;> omega

theorem index_lt (u j : ℕ) : ∀ t lo, s.index u j lo t < 2 ^ t
  | 0, _ => by simp [index]
  | t + 1, lo => by
    have := index_lt u j t (lo + 1)
    have := Bool.toNat_le (u.testBit (s.columns * lo + j))
    rw [index, pow_succ]; omega

theorem index_testBit (u j : ℕ) : ∀ t lo w, w < t → (s.index u j lo t).testBit w = u.testBit (s.columns * (lo + w) + j)
  | t + 1, lo, 0, _ => by
    rw [index, Nat.testBit_zero, add_zero]; cases u.testBit _ <;> simp
  | t + 1, lo, w + 1, h => by
    have := Bool.toNat_le (u.testBit (s.columns * lo + j))
    rw [index, Nat.testBit_succ, show (_ + 2 * s.index u j (lo + 1) t) / 2 = s.index u j (lo + 1) t by omega,
      index_testBit u j t (lo + 1) w (by omega), add_assoc lo, add_comm 1]

end Shape

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl
theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> rfl
theorem sg_odd (b : Bool) : sg b % 2 = 1 := by cases b <;> rfl

theorem Shape.abs_seg_le (s : Shape) (u lo hi j v : ℕ) : |s.seg u lo hi j v| ≤ 1 := by
  unfold Shape.seg; split <;> simp [abs_sg]

theorem tableF_single (lo t i e v : ℕ) (hi : i ≤ t) :
    tableF (fun w => (Pi.single (lo + w) 1 : ℕ → ℤ)) (Pi.single (lo + t) 1) i e v =
      if v = lo + t then 1 else if lo ≤ v ∧ v < lo + i then sg (e.testBit (v - lo)) else 0 := by
  simp only [tableF, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : lo ≤ v ∧ v < lo + i
  · have h1 : ¬ v = lo + t := by omega
    rw [sum_eq_single (v - lo), if_pos h, if_pos (show v = lo + (v - lo) by omega), if_neg h1, if_neg h1, zero_add]
    · intro w _ hw; rw [if_neg (by omega)]
    · intro hw; simp at hw; omega
  · rw [sum_eq_zero fun w hw => if_neg (by simp at hw; omega), if_neg h, add_zero]

/-- The sign of the top column. -/
def Shape.flip (s : Shape) (j : ℕ) : ℤ := if j + 1 = s.columns then -1 else 1

/-- The entry that a digit names, with its sign, has the signs of the scalar. -/
theorem Shape.digit_spec (s : Shape) (u m j : ℕ) (h : s.first m < s.first (m + 1)) {t : ℕ} (ht : t = s.first (m + 1) - s.first m - 1) :
    s.digit u m j / 2 < 2 ^ t ∧
      (if s.digit u m j % 2 = 1 then -1 else 1 : ℤ) •
        tableF (fun w => (Pi.single (s.first m + w) 1 : ℕ → ℤ)) (Pi.single (s.first m + t) 1) t (s.digit u m j / 2) =
        s.flip j • s.seg u (s.first m) (s.first (m + 1)) j := by
  have lt := s.index_lt u j t (s.first m)
  have e (x : ℕ) (b : Bool) : (2 * x + b.toNat) / 2 = x ∧ ((2 * x + b.toNat) % 2 = 1 ↔ b) := by cases b <;> simp <;> omega
  simp only [Shape.digit, e, ← ht]
  refine ⟨by split <;> omega, funext fun v => ?_⟩
  simp only [Pi.smul_apply, tableF_single _ _ _ _ _ le_rfl, Shape.seg, Shape.flip, smul_eq_mul]
  by_cases h1 : v = s.first m + t
  · rw [if_pos h1, if_pos (c := s.first m ≤ v ∧ _) (by omega), h1]
    cases u.testBit _ <;> by_cases hj : j + 1 = s.columns <;> simp [hj, sg]
  rw [if_neg h1]
  by_cases h2 : s.first m ≤ v ∧ v < s.first m + t; swap
  · rw [if_neg h2, if_neg (c := s.first m ≤ v ∧ _) (by omega)]; simp
  rw [if_pos h2, if_pos (c := s.first m ≤ v ∧ _) (by omega)]
  have b := s.index_testBit u j t (s.first m) (v - s.first m) (by omega)
  rw [show s.first m + (v - s.first m) = v by omega] at b
  have b' : (2 ^ t - 1 - s.index u j (s.first m) t).testBit (v - s.first m) = !u.testBit (s.columns * v + j) := by
    rw [Nat.sub_sub, add_comm 1, Nat.testBit_two_pow_sub_succ lt, b]; simp; omega
  cases u.testBit (s.columns * (s.first m + t) + j) <;> by_cases hj : j + 1 = s.columns <;> simp [hj, b, b', sg_not]

/-- The columns from `i` up to `top`, by Horner's rule. -/
def acc {G : Type} [AddCommGroup G] (α : ℕ → G) (top i : ℕ) : G := ∑ k ∈ range (top + 1 - i), 2 ^ k • α (i + k)

theorem acc_succ {G : Type} [AddCommGroup G] (α : ℕ → G) {top i : ℕ} (h : i ≤ top) : acc α top i = α i + 2 • acc α top (i + 1) := by
  rw [acc, acc, show top + 1 - i = top + 1 - (i + 1) + 1 by omega, sum_range_succ', smul_sum, add_comm]
  simp [pow_succ', mul_smul, add_assoc, add_comm 1]

theorem acc_top {G : Type} [AddCommGroup G] (α : ℕ → G) (top : ℕ) : acc α top top = α top := by simp [acc]

theorem acc_odd {α : ℕ → ℤ} (h : ∀ j, α j % 2 = 1) {top i : ℕ} (hi : i ≤ top) : acc α top i % 2 = 1 := by
  rw [acc_succ α hi, two_smul]; have := h i; omega

theorem abs_acc_lt {α : ℕ → ℤ} (h : ∀ j, |α j| ≤ 1) (top i : ℕ) : |acc α top i| < 2 ^ (top + 1 - i) := by
  rw [acc]
  induction top + 1 - i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have : |(2 ^ n : ℕ) • α (i + n)| ≤ 2 ^ n := by
      rw [nsmul_eq_mul, abs_mul]; push_cast; rw [abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) (h _)
    have := abs_add_le (∑ k ∈ range n, 2 ^ k • α (i + k)) ((2 ^ n : ℕ) • α (i + n))
    omega

theorem two_abs_acc_le {α : ℕ → ℤ} {S n : ℤ} (h : ∀ j, |α j| ≤ S) (hS : S ≤ n) {top : ℕ} (h0 : |acc α top 0| ≤ n) :
    ∀ i ≤ top, 2 * |acc α top (i + 1)| ≤ n + S := by
  have step (i : ℕ) (hi : i ≤ top) (H : |acc α top i| ≤ n) : 2 * |acc α top (i + 1)| ≤ n + S := by
    rw [acc_succ α hi, two_smul] at H
    have := abs_le.1 H; have := abs_le.1 (h i)
    rcases abs_cases (acc α top (i + 1)) with e | e <;> omega
  intro i
  induction i with
  | zero => exact fun hi => step 0 hi h0
  | succ i ih => exact fun hi => step _ hi (by have := ih (by omega); omega)

theorem sum_sg (u : ℕ) : ∀ L : ℕ, ∑ i ∈ range L, sg (u.testBit i) * 2 ^ i = 2 * (u % 2 ^ L : ℕ) - (2 ^ L - 1)
  | 0 => by simp [Nat.mod_one]
  | L + 1 => by
    rw [sum_range_succ, sum_sg u L, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ L) with e | e <;> simp [e, sg] <;> ring

theorem sum_range_mul' (g : ℕ → ℤ) (c : ℕ) : ∀ t : ℕ, ∑ i ∈ range (c * t), g i = ∑ v ∈ range t, ∑ j ∈ range c, g (c * v + j)
  | 0 => by simp
  | t + 1 => by rw [mul_add, mul_one, sum_range_add, sum_range_mul' g c t, sum_range_succ]

/-- All columns together give `2 u - (2 ^ places - 1)`. -/
theorem Shape.acc_all {s : Shape} (p : s.shift = 0) {c : ℕ} (hc : s.columns = c + 1) {u : ℕ} (hu : u < 2 ^ (s.columns * s.teeth)) :
    acc (fun j => s.val (s.seg u 0 s.teeth j)) c 0 = 2 * u - (2 ^ (s.columns * s.teeth) - 1) := by
  have := sum_sg u (s.columns * s.teeth)
  rw [Nat.mod_eq_of_lt hu, sum_range_mul', sum_comm] at this
  rw [← this, acc, Nat.sub_zero, ← hc]
  refine sum_congr rfl fun j _ => ?_
  rw [Shape.val_plain p, smul_sum]
  refine sum_congr rfl fun v hv => ?_
  simp [Shape.seg, mem_range.1 hv, pow_add]; ring

end NistP.SmallBase
