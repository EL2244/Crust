import Graupel.Seeded.Proof.Transcript
/-! # The statistic and the verdict decode -/
noncomputable section
namespace Graupel.Seeded
open Classical Finset Scheme

/-- A sum within `29.52 K + 1/2` of the scaled phase decodes to the plaintext. -/
theorem decode_near {K M P' T : ℕ} [NeZero M] {ε error : ℝ} {x v k : ℤ} (hM : M = P' * T) (hP : 62 * K + 2 < P') (hT : 0 < T)
    (hε : T * ε ≤ 1 / 100) (herr : |error| < ε) (hx : |(x : ℝ) - M * (v / T + error + k)| ≤ 1 / 2 + K * 29.52) :
    (((((x : ZMod M)).val + P' / 2) / P' : ℕ) : ℤ) ≡ v [ZMOD T] := by
  subst hM
  have hP0 : (0 : ℝ) < P' := by exact_mod_cast (by omega : 0 < P')
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hPK : (62 * K + 3 : ℝ) ≤ P' := by exact_mod_cast hP
  have h3 : |(P' * T * error : ℝ)| ≤ P' / 100 := by
    rw [abs_mul, abs_of_pos (mul_pos hP0 hT0), mul_assoc, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left herr.le hT0.le).trans hε) hP0.le
  rw [show ((P' * T : ℕ) : ℝ) * (v / T + error + k) = P' * (v + k * T) + P' * T * error by push_cast; field_simp; ring] at hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = x - P' * (v + k * T) := ⟨_, rfl⟩
  have h7 : |2 * d| < P' := by
    have : |2 * (d : ℝ)| < P' := by
      rw [hd, abs_lt]
      rw [abs_le] at hx h3
      push_cast
      constructor <;> linarith [hx.1, hx.2, h3.1, h3.2]
    exact_mod_cast this
  rw [abs_lt] at h7
  have h8 : (((x : ZMod (P' * T)).val : ℤ) + P' / 2) = d + P' / 2 + P' * (v + (k - x / (P' * T : ℕ)) * T) := by
    rw [ZMod.val_intCast, Int.emod_def, hd]; push_cast; ring
  push_cast at h8 ⊢
  rw [h8, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  exact Int.modEq_iff_dvd.2 ⟨-(k - x / (P' * T)), by ring⟩

theorem decodes : Decodes := by
  rintro N e f S m G t run hm ht hG hrun hc s a P' T ε v hT hM hP ⟨φ, centre, draw, error, k, herr, hsum, h0, hB⟩ j y hy
  have small : ∀ a : ℝ, 50 ≤ a → (2 : ℝ) ^ (-a) ≤ 1 / 2 ^ 50 := fun a ha => by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ha)).trans_eq ?_
    rw [Real.rpow_neg (by norm_num), one_div, show (50 : ℝ) = (50 : ℕ) by norm_num, Real.rpow_natCast]
  have hT' : 0 < T ∧ T * ε ≤ 1 / 100 := by
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, (mul_le_mul_of_nonneg_left (small 101 (by norm_num)) (by positivity)).trans (by norm_num)⟩
    · exact ⟨by norm_num, (mul_le_mul_of_nonneg_left (small 118 (by norm_num)) (by positivity)).trans (by norm_num)⟩
  have hy : y = Matrix.mulVec 1 (t s) := oneTranscript N e f S m G t run hm ht hG hrun hc _ hy
  have hya : y a = ((∑ B ∈ S.sets, draw B : ℤ) : ZMod (S.modulus s)) := by
    rw [hy, Matrix.one_mulVec, ht s, Finset.sum_apply, Int.cast_sum]
    exact sum_congr rfl fun B h => (hB B h).1
  rw [hya]
  refine decode_near hM hP hT'.1 hT'.2 herr (k := k) ?_
  rw [← hsum, mul_sum, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ B ∈ S.sets.erase ∅, |(draw B : ℝ) - (S.modulus s : ℕ) * φ B| ≤ #(S.sets.erase ∅) * 29.52 := by
    refine (sum_le_card_nsmul _ _ 29.52 fun B h => ?_).trans (by simp)
    have h2 := (hB B (mem_of_mem_erase h)).2 (ne_of_mem_erase h)
    have := abs_sub_le (draw B : ℝ) (centre B) ((S.modulus s : ℕ) * φ B)
    linarith [h2.1, h2.2]
  by_cases h : ∅ ∈ S.sets
  · rw [← add_sum_erase _ _ h, h0, abs_sub_comm]
    exact add_le_add (abs_sub_round _) h1
  · rw [erase_eq_of_notMem h] at h1 ⊢
    linarith
end Graupel.Seeded
