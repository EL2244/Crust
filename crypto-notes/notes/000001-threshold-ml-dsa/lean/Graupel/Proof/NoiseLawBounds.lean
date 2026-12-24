import Graupel.Proof.NoiseLawFar
import Graupel.Proof.NoiseLawPairs
import Graupel.Proof.NoiseRuleSpec
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows
open Graupel.RingOk (X)

theorem total_above {M : Type} [AddCommMonoid M] (f : Emb → M) : ∑ z ∈ points, above f z = ∑ σ, f σ :=
  sum_fiberwise_of_maps_to (fun σ _ => mem_image_of_mem _ (mem_univ σ)) f
theorem rms_mono {f g : ℂ → ℝ} (pos : ∀ z, 0 ≤ f z) (le : ∀ z, f z ≤ g z) : rms f ≤ rms g :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sum_le_sum fun z _ => pow_le_pow_left₀ (pos z) (le z) 2) (by norm_num))
theorem rms_eq (f : ℂ → ℝ) : rms f = √(∑ z ∈ points, f z ^ 2) / 16 := by
  rw [rms, Real.sqrt_div' _ (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem rms_add (f g : ℂ → ℝ) : rms (fun z => f z + g z) ≤ rms f + rms g := by
  simp only [rms_eq, ← add_div]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by norm_num)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt points f g
  have hf := Real.sq_sqrt (sum_nonneg fun z (_ : z ∈ points) => sq_nonneg (f z))
  have hg := Real.sq_sqrt (sum_nonneg fun z (_ : z ∈ points) => sq_nonneg (g z))
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith
theorem mean_le_rms (hc : #points = 256) (n : ℂ → ℂ) : ‖∑ z ∈ points, n z‖ / 256 ≤ rms (‖n ·‖) := by
  have := cauchy points (fun _ => 1) n
  simp only [one_mul, norm_one, one_pow, sum_const, hc, nsmul_eq_mul, mul_one] at this
  rw [show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  rw [rms_eq]; linarith
theorem le_most (f : ℂ → ℝ) {z : ℂ} (hz : z ∈ points) : f z ≤ most f := (le_fold_max _).2 (.inr ⟨z, hz, le_rfl⟩)
theorem most_nonneg (f : ℂ → ℝ) : 0 ≤ most f := (le_fold_max _).2 (.inl le_rfl)

theorem sum_energy (s : Finset Emb) {t : Emb → ℂ} {p q : Emb → ℝ} (h : ∀ σ, ‖t σ‖ ≤ √(p σ * q σ)) (hp : ∀ σ, 0 ≤ p σ)
    (hq : ∀ σ, 0 ≤ q σ) : ‖∑ σ ∈ s, t σ‖ ≤ √((∑ σ ∈ s, p σ) * ∑ σ ∈ s, q σ) := by
  rw [Real.sqrt_mul (sum_nonneg fun σ _ => hp σ)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun σ _ => (h σ).trans_eq (Real.sqrt_mul (hp σ) _)).trans
    (Real.sum_sqrt_mul_sqrt_le s hp hq))
theorem part {t : Emb → ℂ} {m p q : Emb → ℝ} {T : ℝ} (hm : ∀ σ, ‖t σ‖ ≤ m σ) (h : ∀ σ, ‖t σ‖ ≤ √(p σ * q σ))
    (hp : ∀ σ, 0 ≤ p σ) (hq : ∀ σ, 0 ≤ q σ) (hT : ∑ σ, q σ ≤ T) :
    rms (‖above t ·‖) ≤ min (rms (above m)) √(most (above p) * T / 256) ∧
      ‖∑ z ∈ points, above t z‖ ≤ min (total (above m)) √(total (above p) * T) := by
  have l1 (z : ℂ) : ‖above t z‖ ≤ above m z := (norm_sum_le ..).trans (sum_le_sum fun σ _ => hm σ)
  refine ⟨le_min (rms_mono (fun _ => norm_nonneg _) l1) (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))),
    le_min ((norm_sum_le ..).trans (sum_le_sum fun z _ => l1 z)) ?_⟩
  · refine le_trans (sum_le_sum fun z hz => ?_) ((mul_sum ..).symm.trans_le
      (mul_le_mul_of_nonneg_left ((total_above q).trans_le hT) (most_nonneg _)))
    have q0 : 0 ≤ above q z := sum_nonneg fun σ _ => hq σ
    have p0 : 0 ≤ above p z := sum_nonneg fun σ _ => hp σ
    exact ((Real.le_sqrt (norm_nonneg _) (mul_nonneg p0 q0)).1 (sum_energy _ h hp hq)).trans
      (mul_le_mul_of_nonneg_right (le_most _ hz) q0)
  · rw [total_above t, show total (above p) = _ from total_above p]
    exact (sum_energy _ h hp hq).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT (sum_nonneg fun σ _ => hp σ)))
theorem far_energy {S : RingSk} (hS : Inside S) (ms : List Auto) :
    ∑ σ : Emb, ∑ i : Fin ms.length, ‖σ (ms[i] S)‖ ^ 2 ≤ ms.length * (2 * etot) := by
  rw [sum_comm]
  simpa using sum_le_card_nsmul univ _ (2 * etot) fun (i : Fin ms.length) _ => (all_moved ms[i] S).trans (all_inside hS)

theorem bounds_held (hc : #points = 256) (hP : Profile) : Bounds := fun S w x f l hS hx h => by
  choose d r F e hd hr hF using meets_iff.1 h
  have own0 (σ) : 0 ≤ x.own σ := (norm_nonneg _).trans (own_le (hd σ))
  have lu (σ) : ‖l σ * (x.b σ + d σ)‖ ≤ ‖l σ‖ * x.own σ :=
    (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (own_le (hd σ)) (norm_nonneg _))
  have own := part (t := fun σ => l σ * (x.b σ + d σ) * σ S) (m := fun σ => ‖l σ‖ * x.own σ * smax)
    (p := fun σ => (‖l σ‖ * x.own σ) ^ 2) (q := fun σ => ‖σ S‖ ^ 2)
    (fun σ => (norm_mul ..).trans_le (mul_le_mul (lu σ) (hS.1 σ) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (own0 σ))))
    (fun σ => by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg (mul_nonneg (norm_nonneg _) (own0 σ)) (norm_nonneg _)), norm_mul]
      exact mul_le_mul_of_nonneg_right (lu σ) (norm_nonneg _))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (all_inside hS)
  have far := part (t := fun σ => l σ * F σ) (m := fun σ => ‖l σ‖ * √(x.f2 σ * profile x.ms))
    (p := fun σ => ‖l σ‖ ^ 2 * x.f2 σ) (q := fun σ => ∑ i : Fin x.ms.length, ‖σ (x.ms[i] S)‖ ^ 2)
    (fun σ => (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left ((hF σ).norm_le (hP S _ hS σ)) (norm_nonneg _)))
    (fun σ => by
      rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_left ((hF σ).norm_le le_rfl) (norm_nonneg _))
    (fun σ => mul_nonneg (sq_nonneg _) (hF σ).nonneg) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (far_energy hS _)
  simp only [← mul_assoc _ (x.ms.length : ℝ)] at far
  have rest (z) : ‖above (fun σ => l σ * r σ) z‖ ≤ x.rest l z := (norm_sum_le ..).trans (sum_le_sum fun σ _ =>
    (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hr σ) (norm_nonneg _)))
  have split (z) : above (fun σ => l σ * f σ) z = x.open0 l z + above (fun σ => l σ * r σ) z +
      above (fun σ => l σ * (x.b σ + d σ) * σ S) z + above (fun σ => l σ * F σ) z := by
    simp only [Claim.open0, above, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by rw [e, hx]; simp only [Pi.zero_apply]; ring
  have whole : rms (‖above (fun σ => l σ * f σ) ·‖) ≤ x.norm l := by
    refine (rms_mono (fun _ => norm_nonneg _) fun z => ?_).trans ((rms_add ..).trans (add_le_add ((rms_add ..).trans
      (add_le_add (rms_add (‖x.open0 l ·‖) (x.rest l)) own.1)) far.1))
    rw [split]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add le_rfl (rest z))) le_rfl)) le_rfl)
  refine ⟨whole, le_min (div_le_div_of_nonneg_right ?_ (by norm_num)) ((mean_le_rms hc _).trans whole)⟩
  simp only [split, sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add le_rfl ((norm_sum_le ..).trans (sum_le_sum fun z _ => rest z)))) own.2)) far.2)
end Graupel.Proof.Noise.Law
