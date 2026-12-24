import Ogive.Proof.Attempt.Dither
import Rime.Proof.Figures.Joins
/-! # Value and count of a nonce are nearly uniform and independent -/
noncomputable section
namespace Ogive
open Classical Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (Good ec eps ix sig abar vq nv dens sum_ix ix_inl ix_inr)
open Rime.Lemmas.Hybrids (nsq Nd)
open AllLive (wt shift)

theorem sig_sq {V : ℕ} : √((1 : ℕ) * (32 * V) : ℝ) ^ 2 = 32 * V ∧ √((1 : ℕ) * V : ℝ) ^ 2 = V :=
  ⟨by rw [sq_sqrt (by positivity)]; simp, by rw [sq_sqrt (by positivity)]; simp⟩
theorem nsq_third {V : ℕ} (hV : 0 < V) (c : Challenge) (X : Pair) :
    nsq (sig V) (ix (third c X)) = wt (shift c X) (shift c X) / (288 * V) := by
  simp only [nsq, sum_ix, ix_inl, ix_inr, Rime.Lemmas.Ring.blk_inl, Rime.Lemmas.Ring.blk_inr, Equiv.apply_symm_apply, third, div_pow,
    sig_sq.1, sig_sq.2, wt, shift]
  push_cast
  rw [add_div, mul_sum, sum_div, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp <;> ring
theorem inner_third {V : ℕ} (hV : 0 < V) (c : Challenge) (X y : Pair) :
    ∑ i, ((ix y i : ℤ) : ℝ) * ix (third c X) i / sig V i ^ 2 = -(wt y (shift c X) / (96 * V)) := by
  simp only [sum_ix, ix_inl, ix_inr, Rime.Lemmas.Ring.blk_inl, Rime.Lemmas.Ring.blk_inr, Equiv.apply_symm_apply, third,
    sig_sq.1, sig_sq.2, wt, shift]
  push_cast
  rw [add_div, mul_sum, sum_div, sum_div, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp <;> ring
theorem card_Vq {k n : ℕ} [Fintype (Rime.Lemmas.Ring.Vq k)] (h : k * 256 = n) : (Fintype.card (Rime.Lemmas.Ring.Vq k) : ℝ) = q ^ n := by
  rw [← h, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_pow]
attribute [local instance 2000] Classical.propDecidable in
/-- The density of a nonce times that of a padded score, summed over a coset. -/
theorem coset_score {V : ℕ} {A : Mat} (hA : Good A) (hV : 0 < V) (c : Challenge) (X : Pair) {B T : ℝ} (hB : 0 < B) (hT : 0 < T)
    (e : B ^ 2 = wt (shift c X) (shift c X) / (288 * V) + T ^ 2) (h : 1183 ^ 2 / V * B ^ 2 ≤ T ^ 2) (w : Vec 6 Fq) (t : ℝ) :
    ∑' y : Pair, (if image A y = w then ENNReal.ofReal (bell 1 V 0 y) else 0) * .ofReal (dens T (t - -(wt y (shift c X) / (96 * V)))) ≤
      .ofReal (dens B t) * .ofReal ((1 + eps) / q ^ 1536) := by
  obtain ⟨w1, w2⟩ := Rime.Constants.width_pos (h := 1) one_pos hV
  have V0 : (0 : ℝ) < V := by exact_mod_cast hV
  let s : Rime.Constants.Shape := ⟨V, 0, 0, 0, 0, 0⟩
  have su : Function.Surjective (abar A) := fun u => by
    obtain ⟨x, hx⟩ := image_surjective A (vq.symm u)
    exact ⟨ix x, by rw [← Rime.Constants.vq_image, hx, AddEquiv.apply_symm_apply]⟩
  have j := (Rime.Constants.coset_joined (abar A) (v := ix (third c X)) su (Rime.Lemmas.Ring.blk_pos w1 w2)
    (div_pos (by norm_num) (sqrt_pos.2 V0)) Rime.Constants.eps_le_half.1 (Rime.Constants.good_omega hA s hV) hT hB
    (by rw [e, ← nsq_third hV]) (by rw [div_pow, sq_sqrt V0.le]; exact h) (vq w) t).2
  rw [← Rime.Constants.tsum_coset, card_Vq (n := 1536) rfl] at j
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) j
  split_ifs
  · rw [← inner_third hV, ← ENNReal.ofReal_mul' (Rime.Constants.dens_pos hT _).le]
    simp only [bell, Rime.Constants.ix_zero, Pi.zero_apply, sub_zero]
  · exact zero_mul _

theorem joints_of (pts : Points) (nm : NonceMass) : Joints := by
  intro ρ A c X v n hV hG hA hB short
  have V0 : 0 < ρ.V := lt_trans (by norm_num) hV
  have V0' : (0 : ℝ) < ρ.V := by exact_mod_cast V0
  have u := ρ.u₁_pos.ne'
  have z : 0 < ρ.ζ * ρ.B ^ 2 := mul_pos (div_pos (by norm_num) V0') (pow_pos hB 2)
  set ν := (wt (shift c X) (shift c X) / (288 * ρ.V) : ℝ) with hν
  have d : ρ.ζ * ρ.B ^ 2 ≤ ρ.B ^ 2 - ν := by linarith
  have hT : 0 < √(ρ.B ^ 2 - ν) := sqrt_pos.2 (z.trans_le d)
  have T2 : √(ρ.B ^ 2 - ν) ^ 2 = ρ.B ^ 2 - ν := sq_sqrt (z.trans_le d).le
  let f (s : ℝ) : ℝ≥0∞ := kernel ρ.g (fun k => ind (k = n)) ((ρ.Λ / 3 + ρ.B ^ 2 / 2 - s) / ρ.u₁)
  have hf : Measurable f := (measurable_kernel _ _).comp (by fun_prop)
  have one : ρ.single n = nv ρ.B f := by
    rw [← mean_ind_eq, Row.single, mean_rounded]
    exact MeasureTheory.lintegral_congr fun ξ => congrArg _ (by field_simp)
  have cnt (y : Pair) : ρ.exactCount y c X n = nv √(ρ.B ^ 2 - ν) fun s => f (-(wt y (shift c X) / (96 * ρ.V)) + s) := by
    rw [← mean_ind_eq, Row.exactCount, mean_rounded, ← hν]
    refine MeasureTheory.lintegral_congr fun ξ => congrArg _ ?_
    generalize (wt y (shift c X) / (96 * ρ.V) : ℝ) = l
    field_simp; ring
  set K := (Fintype.card ρ.Value : ℝ≥0∞)⁻¹
  have e1 : eps < 1 := Rime.Constants.eps_le_half.2.trans_lt (by norm_num)
  have e0 := Rime.Constants.eps_le_half.1
  have qp : (0 : ℝ) < q ^ 1536 := pow_pos (by norm_num [q]) _
  let p (y : Pair) : ℝ≥0∞ := K * .ofReal (q ^ 1536 / (1 - eps)) * if image A y = ρ.point v then .ofReal (bell 1 ρ.V 0 y) else 0
  rw [one]
  refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (Rime.Constants.mix_le p (fun y => -(wt y (shift c X) / (96 * ρ.V))) hT hB hf fun t => ?_)
  · rw [← mul_assoc, cnt]
    refine mul_le_mul_left ?_ _
    by_cases h0 : ρ.exactNonce A y = 0
    · rw [h0, zero_mul]; exact zero_le
    by_cases hv : ρ.value (image A y) = v
    · have : image A y = ρ.point v := by rw [← hv, (pts ρ hG).2 _ ((nm ρ A y hV hG hA).1 h0)]
      rw [ind_pos hv, mul_one]
      exact (nm ρ A y hV hG hA).2.trans_eq (by simp only [p, if_pos this]; ring)
    · rw [ind_neg hv, mul_zero]; exact zero_le
  · simp only [p, mul_assoc, ENNReal.tsum_mul_left]
    have := coset_score hA V0 c X hB hT (by rw [T2, ← hν]; ring) (by rw [T2]; exact d) (ρ.point v) t
    rw [mul_left_comm (ENNReal.ofReal ec)]
    refine mul_le_mul_right ((mul_le_mul_right (le_trans (le_of_eq ?_) this) _).trans (le_of_eq ?_)) _
    · exact tsum_congr fun y => by congr
    · rw [mul_comm (ENNReal.ofReal (dens _ _)), ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg qp.le (by linarith)), ec]
      congr 2
      have : 1 - eps ≠ 0 := by linarith
      generalize (q : ℝ) ^ 1536 = Q at qp
      field_simp
end Ogive
