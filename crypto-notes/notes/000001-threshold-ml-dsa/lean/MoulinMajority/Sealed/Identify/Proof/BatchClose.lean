import MoulinMajority.Sealed.Identify.Batch
import MoulinMajority.Proof.Correct.Rounding
/-! # The rounded nonce lies at the scaled nonce plus the dithers -/
open Common Moulin
noncomputable section
namespace MoulinMajority.Sealed.Identify.Shape
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Correct

theorem lifts_signed {g Λ : ℕ} (hP : Moulin.P = 2 * g * q * Λ + 1) {ι : Type} (s : Finset ι) (X : ι → Fp) (e : ι → ℤ) (x : ℤ) (hx : ∑ i ∈ s, X i = x) :
    ∃ y : ℤ, ∑ i ∈ s, ((e i + (-(q * Λ) * X i - e i : Fp).valMinAbs : ℤ) : Fq) = y ∧
      |(y : ℝ) - x / (2 * g) - ((∑ i ∈ s, e i : ℤ) : ℝ) / Moulin.P| ≤ #s / 2 + |(x : ℝ)| / (2 * g * Moulin.P) := by
  have hg : (0 : ℝ) < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hP; exact absurd hP (by unfold Moulin.P; omega)
    · exact_mod_cast h
  obtain ⟨k, hk⟩ : (Moulin.P : ℤ) ∣ ∑ i ∈ s, (((Λ : Fp) * X i).val : ℤ) - Λ * x := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, ← mul_sum, hx]
  let a (i : ι) : ℤ := q * ((Λ : Fp) * X i).val + e i
  refine ⟨∑ i ∈ s, roundDiv (a i) - q * k, ?_, ?_⟩
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lift_form, a, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hq, zero_mul, sub_zero]
  · have hP0 : (0 : ℝ) < Moulin.P := by unfold Moulin.P; norm_num
    have hPR : (Moulin.P : ℝ) = 2 * g * q * Λ + 1 := by exact_mod_cast hP
    let ε (i : ι) : ℤ := Moulin.P * roundDiv (a i) - a i
    have hε : |∑ i ∈ s, (ε i : ℝ)| ≤ #s * (Moulin.P / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i _ => ?_
      obtain ⟨h1, h2⟩ := roundDiv_spec (a i)
      have h1' : -(Moulin.P : ℝ) < (ε i : ℝ) * 2 := by exact_mod_cast h1
      have h2' : (ε i : ℝ) * 2 ≤ Moulin.P := by exact_mod_cast h2
      clear_value ε; clear h1 h2 hPR hP0; generalize (Moulin.P : ℝ) = p at *
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hy : (Moulin.P : ℤ) * (∑ i ∈ s, roundDiv (a i) - q * k) = q * Λ * x + ∑ i ∈ s, e i + ∑ i ∈ s, ε i := by
      simp only [ε, a, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      linear_combination (q : ℤ) * hk
    have hyR : (Moulin.P : ℝ) * ((∑ i ∈ s, roundDiv (a i) - q * k : ℤ) : ℝ) = q * Λ * x + ((∑ i ∈ s, e i : ℤ) : ℝ) + ∑ i ∈ s, (ε i : ℝ) := by
      exact_mod_cast hy
    generalize ((∑ i ∈ s, roundDiv (a i) - q * k : ℤ) : ℝ) = y at hyR ⊢
    generalize ((∑ i ∈ s, e i : ℤ) : ℝ) = E at hyR ⊢
    have e1 : y - x / (2 * g) - E / Moulin.P = (∑ i ∈ s, (ε i : ℝ)) / Moulin.P - x / (2 * g * Moulin.P) := by
      field_simp; linear_combination 2 * g * hyR - x * hPR
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * g * Moulin.P)]
theorem part_close {ι : Type} {n sc Λ : ℕ} (hP : Moulin.P = 2 * sc * q * Λ + 1) (R : Finset ι) (X : ι → Fin n → Fp) (e : ι → Fin n → ℤ)
    (x : Fin n → ℤ) : ∃ y : Fin n → ℤ, (∀ k, (y k : Fq) = ∑ i ∈ R, ((e i k + (-(q * Λ) * X i k - e i k : Fp).valMinAbs : ℤ) : Fq) +
      ((0 + (-(q * Λ) * ((x k : Fp) - ∑ i ∈ R, X i k) - (0 : ℤ) : Fp).valMinAbs : ℤ) : Fq)) ∧ Close sc (#R + 1) x (∑ i ∈ R, e i) y := by
  choose y h1 h2 using fun k => lifts_signed hP R.insertNone (fun i => i.elim ((x k : Fp) - ∑ i ∈ R, X i k) (X · k)) (fun i => i.elim 0 (e · k))
    (x k) (by rw [sum_insertNone]; simp)
  refine ⟨y, fun k => ?_, fun k => ?_⟩
  · rw [← h1 k, sum_insertNone, add_comm]; rfl
  · have := h2 k
    simpa only [card_insertNone, sum_insertNone, Option.elim, zero_add, Finset.sum_apply] using this
end MoulinMajority.Sealed.Identify.Shape
