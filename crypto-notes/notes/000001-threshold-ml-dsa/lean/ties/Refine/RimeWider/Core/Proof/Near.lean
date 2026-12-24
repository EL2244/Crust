import Common.Tools.Renyi
import MomentMatching.Proof.MaskedSum
/-! # Two rules that differ by a factor near 1

The masses of the masked sums under such rules differ by a factor near 1 too. At second order this costs the square of the difference,
and Hölder's inequality joins it to a bound at the next order. -/
noncomputable section
namespace Refine.RampCore.Proof
open Classical Common Real MomentMatching MeasureTheory
open scoped ENNReal
variable {β : Type}

theorem rpow_le {t a s : ℝ} (t0 : 0 < t) (a0 : 0 ≤ a) (h : |t - 1| ≤ s) (hs : a * s ≤ 1) : t ^ a + a ≤ 1 + a * t + (a * s) ^ 2 := by
  have e : t ^ a ≤ exp (a * (t - 1)) := by
    rw [rpow_def_of_pos t0, mul_comm a]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos t0) a0)
  have x : |a * (t - 1)| ≤ a * s := by rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left h a0
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x.trans hs))).2
  have q : (a * (t - 1)) ^ 2 ≤ (a * s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x 2
  linarith
/-- Masses within a factor `1 + s` of each other. -/
theorem near {p p' : PMF β} {a s : ℝ} (a1 : 1 < a) (s0 : 0 ≤ s) (hs : a * s ≤ 1) (up : RatioLe (.ofReal (1 + s)) p p')
    (lo : RatioLe (.ofReal (1 + s)) p' p) : renyi a p p' ≤ 1 + .ofReal ((a * s) ^ 2) := by
  have a0 : 0 ≤ a := by linarith
  have pt (x : β) : p x ^ a * p' x ^ (1 - a) + .ofReal a * p' x ≤ p' x + .ofReal a * p x + .ofReal ((a * s) ^ 2) * p' x := by
    by_cases z : p' x = 0
    · have : p x = 0 := by simpa [z] using up x
      simp [z, this, show 0 < a by linarith]
    have z' : p x ≠ 0 := fun e => z (by simpa [e] using lo x)
    obtain ⟨u, u0, eu⟩ : ∃ u : ℝ, 0 < u ∧ p x = .ofReal u :=
      ⟨_, ENNReal.toReal_pos z' (p.apply_ne_top x), (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm⟩
    obtain ⟨v, v0, ev⟩ : ∃ v : ℝ, 0 < v ∧ p' x = .ofReal v :=
      ⟨_, ENNReal.toReal_pos z (p'.apply_ne_top x), (ENNReal.ofReal_toReal (p'.apply_ne_top x)).symm⟩
    have h1 := up x; have h2 := lo x
    rw [eu, ev, ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
    have t : |u / v - 1| ≤ s := by
      rw [abs_le, le_sub_iff_add_le, le_div_iff₀ v0, sub_le_iff_le_add, div_le_iff₀ v0]
      constructor <;> nlinarith [mul_nonneg s0 s0, mul_nonneg (mul_nonneg s0 s0) u0.le, mul_nonneg s0 v0.le, mul_nonneg s0 u0.le]
    have k := mul_le_mul_of_nonneg_right (rpow_le (div_pos u0 v0) a0 t hs) v0.le
    have e : u ^ a * v ^ (1 - a) = (u / v) ^ a * v := by
      rw [div_rpow u0.le v0.le, rpow_sub v0, rpow_one]; ring
    rw [eu, ev, ENNReal.ofReal_rpow_of_pos u0, ENNReal.ofReal_rpow_of_pos v0]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [e]
    have : (1 + a * (u / v) + (a * s) ^ 2) * v = v + a * u + (a * s) ^ 2 * v := by field_simp
    linarith
  have := ENNReal.tsum_le_tsum pt
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, ← renyi_eq_sum] at this
  rw [add_right_comm] at this
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
/-- Through a distribution `p'` with a larger support, at the next order. -/
theorem through {p p' q : PMF β} {a : ℝ} (a1 : 1 < a) (sub : ∀ x, p' x = 0 → p x = 0) :
    renyi a p q ≤ renyi (a ^ 2) p p' ^ a⁻¹ * renyi (a + 1) p' q ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i0 := inv_pos.2 a0; have i1 := inv_lt_one_of_one_lt₀ a1
  simp only [renyi_eq_sum]
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (holder _ _ i0 i1)
  by_cases z : p' x = 0
  · simp [sub x z, a0]
  rw [ENNReal.mul_rpow_of_nonneg _ _ i0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc, ← mul_assoc (p' x ^ _), ← ENNReal.rpow_add _ _ z (p'.apply_ne_top x),
    show a ^ 2 * a⁻¹ = a by field_simp, show (1 - a ^ 2) * a⁻¹ + (a + 1) * (1 - a⁻¹) = 0 by field_simp; ring,
    show (1 - (a + 1)) * (1 - a⁻¹) = 1 - a by field_simp; ring, ENNReal.rpow_zero, one_mul]
theorem joined {p p' q : PMF β} {a s : ℝ} {ξ : ℝ≥0∞} (a1 : 1 < a) (s0 : 0 ≤ s) (hs : a ^ 2 * s ≤ 1) (up : RatioLe (.ofReal (1 + s)) p p')
    (lo : RatioLe (.ofReal (1 + s)) p' p) (h : renyi (a + 1) p' q ≤ 1 + ξ) : renyi a p q ≤ (1 + .ofReal ((a ^ 2 * s) ^ 2)) * (1 + ξ) := by
  have a0 : 0 < a := by linarith
  have i0 := inv_pos.2 a0; have i1 := inv_lt_one_of_one_lt₀ a1
  have low {x y : ℝ≥0∞} {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) (h : x ≤ 1 + y) : x ^ e ≤ 1 + y :=
    (ENNReal.rpow_le_rpow h e0).trans ((ENNReal.rpow_le_rpow_of_exponent_le le_self_add e1).trans_eq (ENNReal.rpow_one _))
  exact (through a1 fun x z => by simpa [z] using up x).trans
    (mul_le_mul' (low i0.le i1.le (near (by nlinarith) s0 hs up lo)) (low (by linarith) (by linarith) h))

/-- Weights within a factor `k` give masses within `k`, both ways. -/
theorem wP_near [Inhabited β] {f f' : β → ℝ≥0∞} {k : ℝ≥0∞} (k1 : 1 ≤ k) (kt : k ≠ ⊤) (lo : ∀ x, f' x ≤ f x) (up : ∀ x, f x ≤ k * f' x) :
    RatioLe k (wP f) (wP f') ∧ RatioLe k (wP f') (wP f) := by
  have l : ∑' x, f' x ≤ ∑' x, f x := ENNReal.tsum_le_tsum lo
  have u : ∑' x, f x ≤ k * ∑' x, f' x := (ENNReal.tsum_le_tsum up).trans_eq ENNReal.tsum_mul_left
  by_cases h : ∑' x, f' x ≠ 0 ∧ ∑' x, f' x ≠ ⊤
  · have h0 : ∑' x, f x ≠ 0 := fun e => h.1 (nonpos_iff_eq_zero.1 (e ▸ l))
    have h1 : ∑' x, f x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top kt h.2) u
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> rw [Proof.Discrete.wP_apply h0 h1, Proof.Discrete.wP_apply h.1 h.2]
    · rw [← mul_assoc]; exact mul_le_mul' (up x) (ENNReal.inv_le_inv.2 l)
    · rw [mul_left_comm]
      refine mul_le_mul' (lo x) ?_
      have k0 : k ≠ 0 := (zero_lt_one.trans_le k1).ne'
      calc (∑' x, f' x)⁻¹ = k * (k * ∑' x, f' x)⁻¹ := by
            rw [ENNReal.mul_inv (.inl k0) (.inl kt), ← mul_assoc, ENNReal.mul_inv_cancel k0 kt, one_mul]
        _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.2 u) _
  · have h' : ¬ (∑' x, f x ≠ 0 ∧ ∑' x, f x ≠ ⊤) := fun c => h ⟨fun e => c.1 (by simpa [e] using u), ne_top_of_le_ne_top c.2 l⟩
    have : wP f = wP f' := by unfold wP; rw [dif_neg h, dif_neg h']
    rw [this]
    exact ⟨fun x => le_mul_of_one_le_left' k1, fun x => le_mul_of_one_le_left' k1⟩

theorem Rule.integrable (ψ : Rule) {f : ℝ → ℝ} (hf : Measurable f) : Integrable (fun ξ => ψ.ψ (f ξ)) γ1 :=
  Integrable.of_bound (ψ.meas.comp hf).aestronglyMeasurable 1 (.of_forall fun ξ => by rw [Real.norm_of_nonneg (ψ.mem _).1]; exact (ψ.mem _).2)
variable {ι G κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
theorem lawP_near {ψ ψ' : Rule} {η : ℝ} (η0 : 0 ≤ η) (lo : ∀ x, ψ'.ψ x ≤ ψ.ψ x) (up : ∀ x, ψ.ψ x ≤ (1 + η) * ψ'.ψ x)
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) {θ : κ → (ι → ℤ) → ℝ → ℝ} (m : ∀ i r, Measurable (θ i r)) (w : κ → G) (Cs : ι → ℤ) :
    let k := ENNReal.ofReal ((1 + η) ^ Fintype.card κ)
    RatioLe k (lawP Ab σ ψ θ w Cs) (lawP Ab σ ψ' θ w Cs) ∧ RatioLe k (lawP Ab σ ψ' θ w Cs) (lawP Ab σ ψ θ w Cs) := by
  have a1 (i r) : acc ψ' (θ i) r ≤ acc ψ (θ i) r := integral_mono (Rule.integrable _ (m i r)) (Rule.integrable _ (m i r)) fun _ => lo _
  have a2 (i r) : acc ψ (θ i) r ≤ (1 + η) * acc ψ' (θ i) r :=
    (integral_mono (Rule.integrable _ (m i r)) ((Rule.integrable _ (m i r)).const_mul _) fun _ => up _).trans_eq (integral_const_mul ..)
  refine wP_near (ENNReal.one_le_ofReal.2 (one_le_pow₀ (by linarith))) ENNReal.ofReal_ne_top (fun Z => ENNReal.tsum_le_tsum fun r => ?_) fun Z => ?_
  · split_ifs
    · exact Finset.prod_le_prod' fun i _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (a1 i _)) _
    · exact le_rfl
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    split_ifs
    · rw [ENNReal.ofReal_pow (by linarith), ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod' fun i _ => ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by linarith)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (a2 i _)) _
    · exact zero_le
end Refine.RampCore.Proof
