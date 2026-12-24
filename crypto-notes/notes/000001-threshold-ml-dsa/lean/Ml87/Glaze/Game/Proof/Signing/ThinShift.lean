import Ml87.Glaze.Common.Smoothing.Proof.Image
-- A copy of `Glaze.Game.Proof.Signing.ThinShift` at the constants of ML-DSA-87.
/-! # Sums over an ideal with places left out: shifts -/
noncomputable section
namespace Glaze.Game.Signing.Dropped
open Real Finset Common Common.Smoothing

/-- A weight of product form lies above each product that leaves out at most `j0` places, `j1` of them in one row, and its sum over the
ideal is at most `b`. -/
def Held (n j0 j1 : ℕ) (f : Fq → ℝ) (J : Finset (Fin 256)) (b : ℝ) : Prop :=
  ∃ (c : ℝ) (F : Rq → ℝ), 0 ≤ c ∧ (∀ x, 0 ≤ F x) ∧
    (∀ (D : Fin n → Finset (Fin 256)) (v : Fin n → Rq), ∑ k, #(D k) ≤ j0 → (∀ k, #(D k) ≤ j1) →
      ∏ k, ∏ i ∈ (D k)ᶜ, f (v k i) ≤ c * ∏ k, F (v k)) ∧ c * (∑ x ∈ WJ J, F x) ^ n ≤ b

theorem drop_le {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {z : ℝ} (hz : 0 < z) (D : Finset ι) :
    ∏ i ∈ Dᶜ, g i ≤ z ^ #D * ∏ i, (g i + z⁻¹) := by
  have hi : 0 < z⁻¹ := inv_pos.2 hz
  have h1 : 1 ≤ z ^ #D * ∏ i ∈ D, (g i + z⁻¹) := by
    rw [← prod_const, ← prod_mul_distrib, ← prod_const_one (s := D)]
    refine prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => ?_
    rw [mul_add, mul_inv_cancel₀ hz.ne']
    exact le_add_of_nonneg_left (mul_nonneg hz.le (hg i))
  rw [← prod_mul_prod_compl D, ← mul_assoc]
  refine (prod_le_prod₀ (fun i _ => hg i) fun i _ => le_add_of_nonneg_right hi.le).trans (le_mul_of_one_le_left ?_ h1)
  exact prod_nonneg fun i _ => add_nonneg (hg i) hi.le

theorem sum_mix {ι F : Type} [Fintype ι] [DecidableEq ι] [Fintype F] [Add F] (W : Finset (ι → F)) {f g ω : F → ℝ} (hω : ∀ c, 0 ≤ ω c)
    (h : ∀ t, g t = ∑ c, ω c * f (t + c)) {S : ℝ} (hS : ∀ c : ι → F, ∑ x ∈ W, ∏ i, f (x i + c i) ≤ S) :
    ∑ x ∈ W, ∏ i, g (x i) ≤ (∑ c, ω c) ^ Fintype.card ι * S := by
  simp only [h, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  rw [sum_comm, ← sum_pi_prod, sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hS c) (prod_nonneg fun i _ => hω _)

theorem mix_eq {F : Type} [Fintype F] [DecidableEq F] [AddCommGroup F] (f : F → ℝ) {z θ : ℝ} (hθ : θ ≠ 0) (h : ∑ t, f t = θ) (t : F) :
    f t + z⁻¹ = ∑ c, ((if c = 0 then 1 else 0) + (z * θ)⁻¹) * f (t + c) := by
  have e : ∑ c, f (t + c) = θ := (Equiv.sum_comp (Equiv.addLeft t) f).trans h
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, add_zero, ← mul_sum, e]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hθ, mul_one]

theorem mix_sum {F : Type} [Fintype F] [DecidableEq F] [Zero F] (a : ℝ) :
    ∑ c : F, ((if c = 0 then 1 else 0) + a) = 1 + Fintype.card F * a := by
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]

theorem shifted_le {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (c : Rq) : ∑ x ∈ WJ J, ∏ i, th u (x i + c i) ≤ SJ (th u) J := by
  refine le_trans (le_of_eq ?_) (subSum_shift_le hu (IJ J) c)
  unfold subSum
  exact sum_congr (Finset.ext fun x => (mem_WJ J x).trans mem_flt.symm) fun _ _ => rfl

theorem sum_shift {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (J : Finset (Fin 256)) :
    ∑ x ∈ WJ J, ∏ i, (th u (x i) + z⁻¹) ≤ (1 + q * (z * theta u 0)⁻¹) ^ 256 * SJ (th u) J := by
  have hθ := theta_pos hu 0
  have h := sum_mix (WJ J) (g := fun t => th u t + z⁻¹) (fun c => by positivity) (mix_eq (th u) hθ.ne' (sum_th hu)) (shifted_le hu J)
  rwa [mix_sum, card_Fq, Fintype.card_fin] at h

theorem root_le_theta {u p : ℝ} (hu : 0 < u) (h : p ^ 2 ≤ 2 * 3.141592 * u) : p ≤ theta u 0 := by
  have hπ : 3.141592 < π := Real.pi_gt_d6
  rw [theta_zero hu]
  refine (Real.le_sqrt_of_sq_le (by nlinarith)).trans (le_mul_of_one_le_right (sqrt_nonneg _) ?_)
  exact le_add_of_nonneg_right (eps_nonneg u)

/-- A place left out is a mixture of shifts, and no shift raises the sum. -/
theorem held_shift {u z p r B : ℝ} {J : Finset (Fin 256)} (hu : 0 < u) (hz : 1 ≤ z) (hp : 0 < p) (hθ : p ^ 2 ≤ 2 * 3.141592 * u)
    (hr : 8380417 ≤ r * (z * p)) (hB : SJ (th u) J ≤ B) (n j0 j1 : ℕ) :
    Held n j0 j1 (th u) J (z ^ j0 * ((1 + r) ^ 256 * B) ^ n) := by
  have z0 : 0 < z := one_pos.trans_le hz
  have t0 := theta_pos hu 0
  have F0 : ∀ x : Rq, 0 ≤ ∏ i, (th u (x i) + z⁻¹) := fun x => prod_nonneg fun i _ => add_nonneg (th_nonneg _ _) (inv_pos.2 z0).le
  refine ⟨z ^ j0, fun x => ∏ i, (th u (x i) + z⁻¹), by positivity, F0, fun D v h0 _ => ?_, ?_⟩
  · refine (prod_le_prod₀ (fun k _ => prod_nonneg fun i _ => th_nonneg _ _)
      fun k _ => drop_le (g := fun i => th u (v k i)) (fun i => th_nonneg _ _) z0 (D k)).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz h0) (prod_nonneg fun k _ => F0 _)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun x _ => F0 x) ((sum_shift hu z0 J).trans ?_) n) (by positivity)
    have h1 : (q : ℝ) * (z * theta u 0)⁻¹ ≤ r := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
      have r0 : 0 < r := (mul_pos_iff_of_pos_right (mul_pos z0 hp)).1 (by linarith)
      exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root_le_theta hu hθ) z0.le) r0.le)
    have h2 : 0 ≤ 1 + (q : ℝ) * (z * theta u 0)⁻¹ := by positivity
    exact mul_le_mul (pow_le_pow_left₀ h2 (by linarith) 256) hB (zero_le_one.trans (one_le_SJ hu J)) (pow_nonneg (by linarith) 256)

end Glaze.Game.Signing.Dropped
