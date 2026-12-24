import Graupel.Proof.NoiseLawFar
import Graupel.Proof.NoiseRuleSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows

theorem norm_mul_le' {x y : ℂ} {p q : ℝ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) : ‖x * y‖ ≤ p * q :=
  (norm_mul x y).trans_le (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
theorem norm_add_le' {x y : ℂ} {p q : ℝ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) : ‖x + y‖ ≤ p + q :=
  (norm_add_le x y).trans (add_le_add hx hy)

theorem known : Known := fun _ _ a _ f h => meets_iff.2 fun σ =>
  ⟨0, f σ - a σ, 0, by simp [Claim.known], by simp [Claim.known], h σ, far_nil.2 ⟨rfl, le_rfl⟩⟩
theorem seeded : Seeded := fun _ _ _ => meets_iff.2 fun _ =>
  ⟨0, 0, 0, by simp [Claim.seed], by simp [Claim.seed], by simp [Claim.seed], far_nil.2 ⟨rfl, le_rfl⟩⟩
theorem added : Added := fun S w x y f f' h h' => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 h σ
  obtain ⟨d', r', F', a', hd', hr', hF'⟩ := meets_iff.1 h' σ
  refine ⟨d + d', r + r', F + F', ?_, norm_add_le' hd hd', norm_add_le' hr hr', hF.append hF'⟩
  simp only [Claim.add, Pi.add_apply, a, a']; ring
theorem scaled : Scaled := fun S w k x f h => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 h σ
  refine ⟨k σ * d, k σ * r, k σ * F, ?_, norm_mul_le' le_rfl hd, norm_mul_le' le_rfl hr, hF.scale _⟩
  simp only [Claim.scale, Pi.mul_apply, a]; ring
theorem covered : Covered := fun S w big small f ⟨p, s, c⟩ h => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 h σ
  obtain ⟨ce, cg, cf⟩ := c σ
  refine ⟨d + -(big.b σ - small.b σ), r + -(big.a σ - small.a σ), F, by rw [a, s]; ring,
    (norm_add_le' hd (norm_neg _).le).trans cg, (norm_add_le' hr (norm_neg _).le).trans ce, (hF.perm p.symm).mono cf⟩
theorem product : Product := fun S w x y f f' hS ⟨m, s⟩ ⟨m', s'⟩ h h' => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 h σ
  obtain ⟨d', r', F', a', hd', hr', hF'⟩ := meets_iff.1 h' σ
  rw [m] at hF; rw [m'] at hF'
  obtain ⟨rfl, -⟩ := far_nil.1 hF
  obtain ⟨rfl, -⟩ := far_nil.1 hF'
  refine ⟨x.a σ * d' + y.a σ * d + (x.b σ + d) * σ S * (y.b σ + d') + r * (y.b σ + d') + r' * (x.b σ + d),
    x.a σ * r' + y.a σ * r + r * r', 0, ?_, ?_, ?_, far_nil.2 ⟨rfl, le_rfl⟩⟩
  · simp only [Claim.mul, Pi.mul_apply, Pi.add_apply, Pi.zero_apply, a, a', s, s']; ring
  · exact norm_add_le' (norm_add_le' (norm_add_le' (norm_add_le' (norm_mul_le' le_rfl hd') (norm_mul_le' le_rfl hd))
      (norm_mul_le' (norm_mul_le' (own_le hd) (hS σ)) (own_le hd'))) (norm_mul_le' hr (own_le hd'))) (norm_mul_le' hr' (own_le hd))
  · exact norm_add_le' (norm_add_le' (norm_mul_le' le_rfl hr') (norm_mul_le' le_rfl hr)) (norm_mul_le' hr hr')
theorem imaged : Imaged := fun S w h x f hx => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 hx (after σ h)
  refine ⟨0, r, (x.b (after σ h) + d) * σ (h S) + F, ?_, by simp [Claim.image], hr,
    far_cons.2 ⟨_, F, rfl, (hF.map (u := fun k : Auto => σ (k S)) (fun k : Auto => k.trans h) fun _ => rfl).mono ?_⟩⟩
  · rw [a, show after σ h S = σ (h S) from rfl]; simp only [Claim.image, Pi.zero_apply]; ring
  · have := pow_le_pow_left₀ (norm_nonneg _) (own_le hd) 2
    simp only [Claim.image]; linarith
theorem down : Down := fun S w S2 m n t0 t1 key sub x f K h2 hK h => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 (scaled S w (fun _ => 1 / m) x f h) σ
  have a' : f σ / m = _ := (div_eq_inv_mul ..).trans ((congrArg (· * f σ) (one_div _).symm).trans a)
  cases sub
  · refine ⟨d, r + σ Rows.tp ^ n * K σ, F, ?_, hd, norm_add_le' hr (norm_mul_le' le_rfl (by simpa using hK σ)), hF⟩
    rw [a']; simp only [Claim.down, Bool.false_eq_true, if_false]; ring
  · refine ⟨d, r + σ Rows.tp ^ n * (K σ + -(t1 σ * σ S2)), F, ?_, hd, norm_add_le' hr (norm_mul_le' le_rfl
      (norm_add_le' (hK σ) ((norm_neg _).trans_le (norm_mul_le' le_rfl (h2 σ))))), hF⟩
    rw [a']; simp only [Claim.down, if_true]; ring
theorem keyed : Keyed := fun n D E B hB hE => by
  refine (cauchy univ D E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  refine Real.sqrt_le_sqrt ((sum_le_card_nsmul _ _ (B ^ 2) fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hE g) 2).trans ?_)
  simp [mul_comm]
end Graupel.Proof.Noise.Law
