import Glaze.Proof.Moment
import Glaze.Proof.Product
import Glaze.Proof.Figures
import Common.Tools.Given
/-! # Glaze: the hops add up to the bound

Five hops are read from their forms, and the rest is arithmetic. -/
noncomputable section
namespace Glaze.Proof
open Common Classical Real
open scoped ENNReal

lemma win_nonneg (G : PMF Prop) : 0 ≤ win G := ENNReal.toReal_nonneg
lemma bits_lt_one {x : ℝ} (h : 0 < x) : Terms.bits x < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- Dealing until the key passes multiplies the chance by `R` exactly. -/
lemma dealt_eq {R : ℝ} {G G' : PMF Prop} (h : Dealt R G G') : 0 < R ∧ win G = R * win G' := by
  obtain ⟨Key, deal, pass, play, hR, rfl, rfl⟩ := h
  have e := mul_mean_given deal pass fun k => mean (play k) ind
  have e' : (deal.bind fun k => if pass k then play k else .pure False) True =
      mean deal fun k => if pass k then mean (play k) ind else 0 := by
    rw [← mean_ind_true, mean_bind]
    exact mean_congr _ fun k _ => by split <;> simp [ind]
  refine ⟨?_, ?_⟩
  · by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {k | pass k})) (not_lt.1 c)
    linarith
  · rw [win, win, e', ← e, ← mean_ind_true, mean_bind, ENNReal.toReal_mul, ← mul_assoc, mul_comm R, hR, one_mul]

lemma tossed_le (many : ManyPools) {P Qa : ℕ} {G G' : PMF Prop} (h : Tossed P Qa G G') :
    win G ≤ Qa * (1 / (P : ℝ) ^ 4) + win G' := by
  obtain ⟨F, _, _, A, rfl, hA, rfl, rfl⟩ := h
  have m := many F Prop A Qa hA
  rw [← mean_ind_true, mean_map] at m
  have c : (Fintype.card F : ℝ≥0∞) ^ 4 ≠ 0 := pow_ne_zero _ (by simp)
  have s : mean (lawWith (tosses F) A False) (fun r => ind r.1) ≤
      mean (lawWith (tosses F) A False) (fun r => ind (r.1 ∧ ¬ r.2)) + (Qa : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 4 :=
    ((mean_ind_mono _ fun r _ h1 => by tauto).trans (mean_ind_or_le _ (fun r => r.1 ∧ ¬ r.2) fun r => r.2)).trans
      (add_le_add_right m _)
  have := toReal_le_add (mean_ind_ne_top _ _) (ENNReal.div_ne_top (by simp) c) s
  rw [win, win, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  rw [mul_one_div]; linarith

lemma masking_eq (masks : Masked) {G G' : PMF Prop} (h : Masking G G') : G = G' := by
  obtain ⟨N, L, Γ, _, _, _, H, A, rfl, rfl⟩ := h
  exact masks N L Γ Prop H A

variable {t : Terms}

lemma tilted_le (ht : t.InRange) {G G' : PMF Prop} (h : Tilted t G G') :
    win G ≤ (t.Z * Terms.es ^ t.T) ^ t.Qa * exp t.rippleLoss * win G' ^ (1 - 1 / t.α) := by
  obtain ⟨-, h128, -, z1, e0, e1, -, a2, a28, -⟩ := ht
  obtain ⟨r, Ξ, τ, rfl, rfl, steps, rel⟩ := h
  have k1 : 1 ≤ t.Z * Terms.es ^ t.T := one_le_mul_of_one_le_of_one_le z1 (one_le_pow₀ one_le_es)
  have a0 : 0 < t.α := by linarith
  have p0 : 0 ≤ releasePrice t.α t.ε t.hmax := by unfold releasePrice; positivity
  have p := product r _ (.ofReal (exp (t.α * releasePrice t.α t.ε t.hmax))) _ t.α t.Qa t.Qs (by linarith)
    (ENNReal.one_le_ofReal.2 k1) (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) steps fun x s => by
      by_cases m : r.releases x
      · obtain ⟨m1, near, m2, range, m3⟩ := rel x s m
        simp only [m, if_true]
        exact moment_mean a2 a28 e0 e1 h128 _ _ _ m1 near m2 range (by rwa [bits_lit, one_div, ← inv_pow] at m3)
      · simp [m]
  have t1 : 0 ≤ 1 - t.α⁻¹ := by have := inv_le_one_of_one_le₀ (show 1 ≤ t.α by linarith); linarith
  have fin : r.second True ^ (1 - t.α⁻¹) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg t1 (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)] at p
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) p
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow, ← exp_nat_mul, ← exp_mul] at q
  have e : t.Qs * (t.α * releasePrice t.α t.ε t.hmax) * t.α⁻¹ = t.Qs * releasePrice t.α t.ε t.hmax := by field_simp
  rw [e] at q
  rw [one_div, Terms.rippleLoss]
  exact q

lemma scaled_le {G G' : PMF Prop} (h : Scaled t G G') : win G ≤ (Terms.es ^ (t.T + 2)) ^ t.Qa * win G' := by
  obtain ⟨r, rfl, rfl, steps⟩ := h
  have k1 : 1 ≤ Terms.es ^ (t.T + 2) := one_le_pow₀ one_le_es
  have p := scaled r (ENNReal.one_le_ofReal.2 k1) steps
  rw [← ENNReal.ofReal_pow (by linarith)] at p
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) p
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at q

lemma small_le_post : Terms.bits 165.5 + Terms.bits 304 ≤ Terms.bits 165 := by
  have a : Terms.bits 304 ≤ Terms.bits 167 := bits_anti (by norm_num)
  have b : Terms.bits 167 = Terms.bits 165 * (1 / 4) := by
    rw [bits_lit, bits_lit]; norm_num
  have c : Terms.bits 165.5 = Terms.bits 165 * Terms.bits 0.5 := by
    unfold Terms.bits; rw [← rpow_add two_pos]; norm_num
  have d : Terms.bits 0.5 ≤ 3 / 4 := by
    have s : Terms.bits 0.5 * Terms.bits 0.5 = 1 / 2 := by
      unfold Terms.bits; rw [← rpow_add two_pos]; norm_num
    nlinarith [bits_pos 0.5]
  nlinarith [bits_pos 165]

/-- From Game 6 to the end. -/
lemma six_le_core {G : Games} (ht : t.InRange) (h : Hops t G) : win G.six ≤ t.core := by
  have tilt := tilted_le ht h.tilt
  obtain ⟨-, -, -, z1, -, -, g0, a2, -, x0, s0⟩ := ht
  have es1 := one_le_es
  have E1 : 1 ≤ exp t.gridLoss := one_le_exp g0
  have b1 := bits_pos 221
  have b2 := bits_pos 165.5
  have b3 := bits_pos 304
  have b4 := bits_pos 165
  have q0 : 0 ≤ t.Qa * Terms.bits 221 := by positivity
  have sum0 : 0 ≤ t.grid + t.st + t.post := by unfold Terms.post; positivity
  have eight : win G.eight ≤ exp t.gridLoss * (t.grid + t.st + t.post) := by
    have m : win G.mapped ≤ t.grid + Terms.bits 304 + t.st := h.mlwe.trans (by linarith [h.solve])
    have c := h.map.trans (mul_le_mul_of_nonneg_left m (by linarith))
    have l := le_mul_of_one_le_left (show 0 ≤ t.Qa * Terms.bits 221 + Terms.bits 165.5 by positivity) E1
    have s := mul_le_mul_of_nonneg_left small_le_post (show 0 ≤ exp t.gridLoss by linarith)
    unfold Terms.post
    nlinarith [h.caps]
  set K := (Terms.es ^ (t.T + 2)) ^ t.Qa * exp t.gridLoss with hK
  have K1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ es1)) E1
  have i0 : 0 ≤ 1 / t.α := by positivity
  have i1 : 1 / t.α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have half : win G.tilted ≤ K * (t.grid + t.st + t.post) :=
    (scaled_le h.simulate).trans (by rw [hK, mul_assoc]; gcongr)
  have pw : win G.tilted ^ (1 - 1 / t.α) ≤ K * (t.grid + t.st + t.post) ^ (1 - 1 / t.α) := by
    refine (rpow_le_rpow (win_nonneg _) half (by linarith)).trans ?_
    rw [mul_rpow (by linarith) sum0]
    gcongr
    exact (rpow_le_rpow_of_exponent_le K1 (by linarith)).trans_eq (rpow_one K)
  have seven : win G.seven ≤ t.factor * (t.grid + t.st + t.post) ^ (1 - 1 / t.α) := by
    refine (tilt.trans (mul_le_mul_of_nonneg_left pw (by positivity))).trans (le_of_eq ?_)
    rw [hK, Terms.factor, exp_add, mul_pow, ← pow_mul, ← pow_mul,
      show (2 * t.T + 2) * t.Qa = t.T * t.Qa + (t.T + 2) * t.Qa by ring, pow_add]
    ring
  unfold Terms.core
  linarith [h.fresh]

/-- From the real game to Game 5. -/
lemma real_le_bound (many : ManyPools) {G : Games} (h : Hops t G) {x : ℝ} (hx : win G.five ≤ x) :
    win G.real ≤ t.bound x := by
  obtain ⟨R0, one⟩ := dealt_eq h.deal
  have η0 : 0 ≤ t.η := (exp_pos _).le
  have three : win G.three ≤ t.pre + x := by
    have := tossed_le many h.totals
    unfold Terms.pre
    linarith [h.matrix, h.proofs]
  have two := h.engine.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left three _) η0) _)
  have once := mul_le_mul_of_nonneg_left (h.keys.trans (add_le_add_right two _)) R0.le
  have := h.collisions
  unfold Terms.bound Terms.mpc
  linarith

theorem chain_of (many : ManyPools) (masks : Masked) : Chain := fun _ _ ht h late =>
  real_le_bound many h (late.trans (by rw [masking_eq masks h.masks]; exact six_le_core ht h))

theorem chainSampled_of (many : ManyPools) (masks : Masked) : ChainSampled := fun t G ht h samplers => by
  refine real_le_bound many h (samplers.trans ?_)
  have c : win G.five' ≤ t.core := by rw [masking_eq masks h.masks]; exact six_le_core ht h
  have := rpow_le_rpow (win_nonneg _) c (sub_nonneg.2 (bits_lt_one (x := 14) (by norm_num)).le)
  unfold Terms.coreSampled
  gcongr

end Glaze.Proof
