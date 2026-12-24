import Refine.RimeWider.Proof.Piece
/-! # The correlation of a clamped polynomial, as the code sums it -/
noncomputable section
namespace Refine.RimeWider.Matched
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open AllLive (coef)
open Finset (range sum_range_succ sum_congr Ico)
open Refine.Mldsa (read_spec set_get)

/-- A value clamped to -2^30..2^30. -/
def clampV (v : ℤ) : ℤ := max (-2 ^ 30) (min v (2 ^ 30))
def clipf (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => clampV (f k)
theorem clampV_le (v : ℤ) : |clampV v| ≤ 2 ^ 30 := by unfold clampV; rw [abs_le]; omega
theorem clampV_eq {v : ℤ} (h : |v| ≤ 2 ^ 30) : clampV v = v := by unfold clampV; rw [abs_le] at h; omega
/-- A function on Fin 256 read at natural numbers, zero past 255. -/
def ext (f : Fin 256 → ℤ) (k : ℕ) : ℤ := if h : k < 256 then f ⟨k, h⟩ else 0

/-- Coefficient d of f f* is the sum of f(j + d) f(j) below 256 - d, less the sum of f(j + d - 256) f(j) above. -/
theorem corr_split (f : Fin 256 → ℤ) (d : ℕ) (hd : d < 256) :
    AllLive.Tie.corr f ⟨d, hd⟩ = ∑ j ∈ range (256 - d), ext f (j + d) * ext f j -
      ∑ j ∈ Ico (256 - d) 256, ext f (j + d - 256) * ext f j := by
  let t : ℕ → ℤ := fun i => if i < 256 then -ext f i else ext f (i - 256)
  have ht : ∀ j < 256, t j = -ext f j ∧ t (256 + j) = ext f j := fun j hj => by
    simp only [t, if_pos hj, if_neg (show ¬ 256 + j < 256 by omega), show 256 + j - 256 = j by omega, and_self]
  rw [← AllLive.Tie.corr_eq f (ext f) t (fun j => by simp [ext]) ht ⟨d, hd⟩]
  simp only
  rw [← Finset.sum_range_add_sum_Ico _ (show d ≤ 256 by omega)]
  have e1 : ∑ j ∈ range d, ext f j * t (256 - d + j) = -∑ j ∈ Ico (256 - d) 256, ext f (j + d - 256) * ext f j := by
    rw [Finset.sum_Ico_eq_sum_range, show 256 - (256 - d) = d by omega, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp only [t, if_pos (show 256 - d + j < 256 by omega), show 256 - d + j + d - 256 = j by omega]
    ring
  have e2 : ∑ j ∈ Ico d 256, ext f j * t (256 - d + j) = ∑ j ∈ range (256 - d), ext f (j + d) * ext f j := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show 256 - d + (d + j) = 256 + j by omega]
    simp only [t, if_neg (show ¬ 256 + j < 256 by omega), show 256 + j - 256 = j by omega, show d + j = j + d by omega]
  rw [e1, e2]; ring

theorem times_le {f g : Fin 256 → ℤ} {A B : ℤ} (hf : ∀ k, |f k| ≤ A) (hg : ∀ k, |g k| ≤ B) (k : Fin 256) :
    |Rime.times f g k| ≤ 256 * (A * B) := by
  unfold Rime.times
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf 0)
  calc ∑ e, |(if e ≤ k then f (k - e) else -f (k - e)) * g e| ≤ ∑ _e : Fin 256, A * B := Finset.sum_le_sum fun e _ => by
        rw [abs_mul]; split_ifs
        · exact mul_le_mul (hf _) (hg e) (abs_nonneg _) hA
        · rw [abs_neg]; exact mul_le_mul (hf _) (hg e) (abs_nonneg _) hA
    _ = 256 * (A * B) := by simp
theorem corr_le {f : Fin 256 → ℤ} {A : ℤ} (hf : ∀ k, |f k| ≤ A) (d : Fin 256) : |AllLive.Tie.corr f d| ≤ 256 * (A * A) := by
  refine times_le hf (fun m => ?_) d
  unfold Rime.conj; split_ifs
  · exact hf _
  · rw [abs_neg]; exact hf _
theorem corr_clip_le (f : Fin 256 → ℤ) (d : Fin 256) : |AllLive.Tie.corr (clipf f) d| ≤ 2 ^ 68 := by
  have := corr_le (f := clipf f) (A := 2 ^ 30) (fun k => clampV_le _) d
  linarith

/-! ## Words -/
theorem not_val (x : I64) : (~~~x).val = -x.val - 1 := by
  rw [← IScalar.bv_toInt_eq, IScalar.bv_not, BitVec.toInt_not, ← IScalar.bv_toInt_eq, BitVec.toInt_eq_toNat_cond]
  have h := x.bv.isLt
  simp only [IScalarTy.numBits] at *
  generalize x.bv.toNat = n at *
  have hy : ((2 : ℤ) ^ 64 - 1 - (n : ℤ)) % ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 - 1 - (n : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  rw [Int.bmod, hy]
  push_cast
  split_ifs <;> omega
theorem not_sign {s : I64} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) :
    (~~~s).val = if ¬ c then -1 else 0 := by
  rw [not_val, h]; split_ifs <;> simp_all
/-- On a signed word of 64 bits, a mask of the k low bits keeps the remainder mod 2^k, for any sign. -/
theorem i64_and_low (x m : I64) {k : ℕ} (hk : k < 64) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 64 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 64 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl
theorem split_mul (a b : ℤ) : a * (b / 2 ^ 15) * 2 ^ 15 + a * (b % 2 ^ 15) = a * b := by
  have := Int.mul_ediv_add_emod b (2 ^ 15)
  calc a * (b / 2 ^ 15) * 2 ^ 15 + a * (b % 2 ^ 15) = a * (2 ^ 15 * (b / 2 ^ 15) + b % 2 ^ 15) := by ring
    _ = a * b := by rw [this]
end Refine.RimeWider.Matched
