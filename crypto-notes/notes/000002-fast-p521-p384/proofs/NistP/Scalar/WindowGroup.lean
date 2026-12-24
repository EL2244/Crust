import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import NistP.Scalar.Recode

/-!
# Non-exceptional additions

Incomplete addition formulas are right for two finite points that are neither equal nor opposite.
For multiples of one point of order `n` this is a statement about integers modulo `n`.
-/
namespace NistP

section Group
variable {G : Type*} [AddCommGroup G]

/-- `A + B` is not exceptional: both are finite, and they are neither equal nor opposite. -/
structure AddOk (A B : G) : Prop where
  left_ne : A ≠ 0
  right_ne : B ≠ 0
  ne : A ≠ B
  ne_neg : A ≠ -B

/-- `2 R + T` by way of `R + T` (as `(R + T) + R`, or by one formula for a curve through `R` twice and
`T`) is not exceptional: `R + T` is not, and the result is finite.  A routine that doubles `R` and then
adds `T` has other conditions, those of `AddOk (R + R) T`, even if it is written as one piece of code. -/
structure DblAddOk (R T : G) : Prop extends AddOk R T where
  res_ne : R + R + T ≠ 0

theorem AddOk.add_ne {A B : G} (h : AddOk A B) : A + B ≠ 0 :=
  fun e => h.ne_neg (eq_neg_of_add_eq_zero_left e)

theorem AddOk.symm {A B : G} (h : AddOk A B) : AddOk B A :=
  ⟨h.right_ne, h.left_ne, h.ne.symm, fun e => h.ne_neg (by rw [e, neg_neg])⟩

theorem AddOk.neg_right {A B : G} (h : AddOk A B) : AddOk A (-B) :=
  ⟨h.left_ne, neg_ne_zero.2 h.right_ne, h.ne_neg, by rw [neg_neg]; exact h.ne⟩

theorem AddOk.neg_left {A B : G} (h : AddOk A B) : AddOk (-A) B := h.symm.neg_right.symm

/-- Made as `(R + T) + R`, the second addition is not exceptional either. -/
theorem DblAddOk.second {R T : G} (h : DblAddOk R T) : AddOk (R + T) R :=
  ⟨h.toAddOk.add_ne, h.left_ne, fun e => h.right_ne (by simpa using e),
    fun e => h.res_ne (by rw [add_right_comm, e, neg_add_cancel])⟩

end Group

/-- `a` is not a multiple of `n`. -/
def NzMod (n : ℕ) (a : ℤ) : Prop := ¬ (n : ℤ) ∣ a

instance (n : ℕ) (a : ℤ) : Decidable (NzMod n a) := by unfold NzMod; infer_instance

/-- `AddOk` for the multiples `a` and `b` of a point of order `n`. -/
def AddOkZ (n : ℕ) (a b : ℤ) : Prop := NzMod n a ∧ NzMod n b ∧ NzMod n (a - b) ∧ NzMod n (a + b)

/-- `DblAddOk` for the multiples `a` and `b` of a point of order `n`. -/
def DblAddOkZ (n : ℕ) (a b : ℤ) : Prop := AddOkZ n a b ∧ NzMod n (2 * a + b)

instance (n : ℕ) (a b : ℤ) : Decidable (AddOkZ n a b) := by unfold AddOkZ; infer_instance
instance (n : ℕ) (a b : ℤ) : Decidable (DblAddOkZ n a b) := by unfold DblAddOkZ; infer_instance

theorem nzMod_of_abs_lt {n : ℕ} {a : ℤ} (h0 : a ≠ 0) (h : |a| < n) : NzMod n a :=
  fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd h)

theorem NzMod.neg {n : ℕ} {a : ℤ} (h : NzMod n a) : NzMod n (-a) := fun hd => h (dvd_neg.1 hd)

theorem nzMod_neg {n : ℕ} {a : ℤ} : NzMod n (-a) ↔ NzMod n a := not_congr dvd_neg

theorem NzMod.two_mul {n : ℕ} (hn : n % 2 = 1) {a : ℤ} (h : NzMod n a) : NzMod n (2 * a) := by
  rintro ⟨c, hc⟩
  apply h
  have hn' : (n : ℤ) = 2 * (n / 2 : ℕ) + 1 := by omega
  refine ⟨a - c * (n / 2 : ℕ), ?_⟩
  have : (n : ℤ) * (a - c * (n / 2 : ℕ)) = n * a - (n * c) * (n / 2 : ℕ) := by ring
  rw [this, ← hc]
  nth_rewrite 1 [hn']
  ring

theorem NzMod.two_pow_mul {n : ℕ} (hn : n % 2 = 1) {a : ℤ} (h : NzMod n a) (j : ℕ) :
    NzMod n (2 ^ j * a) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ', mul_assoc]; exact ih.two_mul hn

theorem NzMod.sgn_mul {n : ℕ} {a : ℤ} (h : NzMod n a) (s : Bool) : NzMod n (sgn s * a) := by
  cases s <;> simp [sgn, h, nzMod_neg]

/-- An odd number below `3 n` in size is a multiple of the odd number `n` only as `n` or `-n`. -/
theorem eq_of_odd_dvd {n : ℕ} {a : ℤ} (ha : a % 2 = 1) (h : |a| < 3 * n) (hd : (n : ℤ) ∣ a) :
    a = n ∨ a = -n := by
  obtain ⟨c, rfl⟩ := hd
  have hn : (0 : ℤ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at ha
    · exact_mod_cast h0
  rw [abs_lt] at h
  have h1 : c < 3 := by nlinarith [h.2]
  have h2 : -3 < c := by nlinarith [h.1]
  have : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

section Bridge
variable {G : Type*} [AddCommGroup G] {P : G} {n : ℕ}

theorem nzMod_iff (hP : addOrderOf P = n) (a : ℤ) : NzMod n a ↔ a • P ≠ 0 := by
  rw [NzMod, ← hP, addOrderOf_dvd_iff_zsmul_eq_zero]

/-- STATUS: For a point `P` of order `n`, adding `a P` and `b P` is not exceptional exactly if
none of `a`, `b`, `a - b`, `a + b` is a multiple of `n`. -/
theorem addOkZ_iff (hP : addOrderOf P = n) (a b : ℤ) : AddOkZ n a b ↔ AddOk (a • P) (b • P) := by
  simp only [AddOkZ, nzMod_iff hP, sub_smul, add_smul, sub_ne_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun e => h4 (by rw [e, neg_add_cancel])⟩
  · intro h
    exact ⟨h.left_ne, h.right_ne, h.ne, h.add_ne⟩

theorem dblAddOkZ_iff (hP : addOrderOf P = n) (a b : ℤ) :
    DblAddOkZ n a b ↔ DblAddOk (a • P) (b • P) := by
  simp only [DblAddOkZ, addOkZ_iff hP, nzMod_iff hP, add_smul, two_mul]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toAddOk, h.res_ne⟩⟩

end Bridge

theorem AddOkZ.symm {n : ℕ} {a b : ℤ} (h : AddOkZ n a b) : AddOkZ n b a :=
  ⟨h.2.1, h.1, by simpa using h.2.2.1.neg, by rw [add_comm]; exact h.2.2.2⟩

theorem AddOkZ.neg_right {n : ℕ} {a b : ℤ} (h : AddOkZ n a b) : AddOkZ n a (-b) :=
  ⟨h.1, h.2.1.neg, by simpa using h.2.2.2, by simpa [sub_eq_add_neg] using h.2.2.1⟩

theorem AddOkZ.neg_left {n : ℕ} {a b : ℤ} (h : AddOkZ n a b) : AddOkZ n (-a) b :=
  h.symm.neg_right.symm

theorem AddOkZ.sgn_mul {n : ℕ} {a b : ℤ} (h : AddOkZ n a b) (s t : Bool) :
    AddOkZ n (sgn s * a) (sgn t * b) := by
  cases s <;> cases t <;> simp [sgn, h, h.neg_left, h.neg_right, h.neg_left.neg_right]

theorem DblAddOkZ.sgn_mul {n : ℕ} {a b : ℤ} (h : DblAddOkZ n a b) (s : Bool) :
    DblAddOkZ n (sgn s * a) (sgn s * b) :=
  ⟨h.1.sgn_mul s s, by
    have := h.2.sgn_mul s
    rwa [show sgn s * (2 * a + b) = 2 * (sgn s * a) + sgn s * b by ring] at this⟩

/-- Multiplying both operands by a power of two (a point `2 ^ j P` for `P`) changes nothing. -/
theorem AddOkZ.two_pow_mul {n : ℕ} (hn : n % 2 = 1) {a b : ℤ} (h : AddOkZ n a b) (j : ℕ) :
    AddOkZ n (2 ^ j * a) (2 ^ j * b) :=
  ⟨h.1.two_pow_mul hn j, h.2.1.two_pow_mul hn j, by rw [← mul_sub]; exact h.2.2.1.two_pow_mul hn j,
    by rw [← mul_add]; exact h.2.2.2.two_pow_mul hn j⟩

/-- The size argument: two nonzero integers of different size whose sizes add up to less than `n`. -/
theorem addOkZ_of_small {n : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a ≠ b) (h2 : a ≠ -b)
    (h : |a| + |b| < n) : AddOkZ n a b := by
  have := abs_nonneg a
  have := abs_nonneg b
  exact ⟨nzMod_of_abs_lt ha (by omega), nzMod_of_abs_lt hb (by omega),
    nzMod_of_abs_lt (sub_ne_zero.2 h1) (lt_of_le_of_lt (abs_sub _ _) h),
    nzMod_of_abs_lt (fun e => h2 (by omega)) (lt_of_le_of_lt (abs_add_le _ _) h)⟩

end NistP
