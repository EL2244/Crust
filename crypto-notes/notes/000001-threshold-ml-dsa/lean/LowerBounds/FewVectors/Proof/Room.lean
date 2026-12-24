import LowerBounds.FewVectors.Proof.Chain
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # From entropy to dimension -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike
open scoped InnerProductSpace

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N q : ℕ}

/-- The product in the count. -/
def ladder (N q : ℕ) (c : ℝ) : ℝ := ∏ t ∈ range (N - q), ((N : ℝ) - t) / (N - t - c)

theorem choose_prod (hq : q ≤ N) (c : ℝ) :
    (N.choose q : ℝ) * ∏ t ∈ range (N - q), ((N : ℝ) - q - t) / (N - t - c) = ladder N q c := by
  have e1 : ∏ t ∈ range (N - q), ((N : ℝ) - q - t) = (N - q).factorial := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun t ht => by rw [Nat.cast_sub (mem_range.1 ht).le, Nat.cast_sub hq]
  have e2 : ∏ t ∈ range (N - q), ((N : ℝ) - t) = (N - q).factorial * N.choose q := by
    rw [← Nat.choose_symm hq, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    exact prod_congr rfl fun t ht => by rw [Nat.cast_sub (by have := mem_range.1 ht; omega)]
  rw [ladder, prod_div_distrib, prod_div_distrib, e1, e2]
  ring

/-- The parabola that meets `ln (ε + s)` at 0 and touches it at `q` lies under it. -/
theorem parabola {ε q s : ℝ} (hε : 0 < ε) (hq : 0 < q) (hs : 0 ≤ s) :
    Real.log ε + s / q * (Real.log (ε + q) - Real.log ε) -
      s * (s - q) * ((Real.log (ε + q) - Real.log ε - q / (ε + q)) / q ^ 2) ≤ Real.log (ε + s) := by
  let F : ℝ → ℝ := fun t => Real.log (ε + t * s) - Real.log ε - s / q * (Real.log (ε + t * q) - Real.log ε) +
    s * (s - q) * ((Real.log (ε + t * q) - Real.log ε - t * q / (ε + t * q)) / q ^ 2)
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (s * t ^ 2 * (s - q) ^ 2 / ((ε + t * q) ^ 2 * (ε + t * s))) t := by
    have h1 : ε + t * s ≠ 0 := by positivity
    have h2 : ε + t * q ≠ 0 := by positivity
    have a1 : HasDerivAt (fun t => ε + t * s) s t := by simpa using ((hasDerivAt_id t).mul_const s).const_add ε
    have a2 : HasDerivAt (fun t => ε + t * q) q t := by simpa using ((hasDerivAt_id t).mul_const q).const_add ε
    have a3 : HasDerivAt (fun t => t * q) q t := by simpa using (hasDerivAt_id t).mul_const q
    have := (((a1.log h1).sub_const (Real.log ε)).sub (((a2.log h2).sub_const (Real.log ε)).const_mul (s / q))).add
      (((((a2.log h2).sub_const (Real.log ε)).sub (a3.div a2 h2)).div_const (q ^ 2)).const_mul (s * (s - q)))
    refine this.congr_deriv ?_
    field_simp
    ring
  have mono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
        have h0 : 0 ≤ t := interior_subset ht
        rw [(d t h0).deriv]; positivity
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [F, zero_mul, add_zero, sub_self, mul_zero, zero_div, one_mul] at this
  linarith

theorem bend_nonneg {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) : 0 ≤ (Real.log (ε + q) - Real.log ε - q / (ε + q)) / q ^ 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hε (add_pos hε hq))
  rw [Real.log_div hε.ne' (add_pos hε hq).ne'] at h
  have e : ε / (ε + q) - 1 = -(q / (ε + q)) := by field_simp; ring
  exact div_nonneg (by linarith) (by positivity)

theorem sum_proj {ι : Type} [Fintype ι] (w : OrthonormalBasis ι 𝕜 E) (Q : Submodule 𝕜 E) :
    ∑ l, ‖Q.starProjection (w l)‖ ^ 2 = finrank 𝕜 Q := by
  have h : LinearMap.IsProj Q (proj Q) := ⟨Q.starProjection_apply_mem, fun v hv => Q.starProjection_eq_self_iff.2 hv⟩
  simp only [← form_proj]
  rw [← tr_eq, tr, h.trace, natCast_re]

/-- Klein's inequality at the best multiplier. -/
theorem finish {ι : Type} [Fintype ι] {ρ : E →ₗ[𝕜] E} (hρ : ρ.IsPositive) (hW : 0 < tr ρ) {A R Z : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hZ : 0 < Z) (he : Ent ρ (tr ρ * Real.log A)) (Q : Submodule 𝕜 E) (hQ : ∀ u, ρ u ∈ Q) (w : OrthonormalBasis ι 𝕜 E)
    (ν : ι → ℝ) (hν : ∀ l, 0 < ν l) (h1 : ∑ l, ν l * ‖Q.starProjection (w l)‖ ^ 2 ≤ Z)
    (h2 : tr ρ * Real.log R ≤ ∑ l, form ρ (w l) * Real.log (ν l)) : tr ρ * A * R ≤ Z := by
  have k := klein hρ he Q hQ w ν (fun l => (hν l).le) (fun l h => absurd h (hν l).ne') (div_pos hW hZ)
  have e := mul_le_mul_of_nonneg_left h1 (div_pos hW hZ).le
  rw [div_mul_cancel₀ _ hZ.ne'] at e
  rw [Real.log_div hW.ne' hZ.ne'] at k
  rw [← Real.log_le_log_iff (by positivity) hZ, Real.log_mul (by positivity) hR.ne', Real.log_mul hW.ne' hA.ne']
  refine le_of_mul_le_mul_left ?_ hW
  linarith

namespace States
variable {P : Fin N → Submodule 𝕜 E} {σ : Sets N q → E →ₗ[𝕜] E}

theorem mean_mem (H : States P σ) {c : ℝ} (hW : 0 < tr (∑ y, σ y)) (hg : tr (tests P * ∑ y, σ y) = c * tr (∑ y, σ y)) :
    0 ≤ c ∧ c ≤ q := by
  constructor
  · refine le_of_mul_le_mul_right ?_ hW
    rw [zero_mul, ← hg, mul_sum, tr_sum]
    exact sum_nonneg fun y _ => (H.seen_mem y).1
  · refine le_of_mul_le_mul_right ?_ hW
    rw [← hg, mul_sum, tr_sum, tr_sum, mul_sum]
    exact sum_le_sum fun y _ => (H.seen_mem y).2

theorem root' (H : States P σ) (hq : q ≤ N) {c : ℝ} (hc : c ≤ q) (hg : tr (tests P * ∑ y, σ y) = c * tr (∑ y, σ y)) :
    0 < ladder N q c / N.choose q ∧ Ent (∑ y, σ y) (tr (∑ y, σ y) * Real.log (ladder N q c / N.choose q)) := by
  have pos (t : ℕ) (ht : t ∈ range (N - q)) : (0 : ℝ) < (N - q - t) / (N - t - c) := by
    have : (t : ℝ) + q < N := by have := mem_range.1 ht; exact_mod_cast (by omega : t + q < N)
    apply div_pos <;> linarith
  have hC : (N.choose q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  rw [← choose_prod hq, mul_div_cancel_left₀ _ hC, Real.log_prod fun t ht => (pos t ht).ne']
  exact ⟨prod_pos pos, H.root hq hc hg⟩

/-- The states need a space of dimension `π ∏ (N - t)/(N - t - c)` or more. -/
theorem dim (H : States P σ) (hq : q ≤ N) {c : ℝ} (hW : 0 < tr (∑ y, σ y)) (hg : tr (tests P * ∑ y, σ y) = c * tr (∑ y, σ y))
    (Q : Submodule 𝕜 E) (hQ : ∀ y u, σ y u ∈ Q) : tr (∑ y, σ y) / N.choose q * ladder N q c ≤ finrank 𝕜 Q := by
  obtain ⟨hA, he⟩ := H.root' hq (H.mean_mem hW hg).2 hg
  have hQ' (u : E) : (∑ y, σ y) u ∈ Q := by
    rw [LinearMap.sum_apply]; exact Q.sum_mem fun y _ => hQ y u
  have hZ : (0 : ℝ) < finrank 𝕜 Q := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hW.ne' ?_)
    have : ∑ y, σ y = 0 := LinearMap.ext fun u => by simpa [Submodule.finrank_eq_zero.1 h] using hQ' u
    simp [this, tr]
  have := finish (LinearMap.isPositive_sum _ fun y _ => H.pos y) hW hA one_pos hZ he Q hQ' (stdOrthonormalBasis 𝕜 E)
    (fun _ => 1) (fun _ => one_pos) (by simp [sum_proj]) (by simp)
  calc _ = tr (∑ y, σ y) * (ladder N q c / N.choose q) * 1 := by ring
    _ ≤ _ := this

omit [FiniteDimensional 𝕜 E] in
theorem norm_sum_sq {ι : Type} (s : Finset ι) (v : ι → E) : ‖∑ i ∈ s, v i‖ ^ 2 ≤ #s * ∑ i ∈ s, ‖v i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

theorem tests_pos (P : Fin N → Submodule 𝕜 E) : (tests P).IsPositive :=
  LinearMap.isPositive_sum _ fun h _ => ⟨(P h).starProjection_isSymmetric, (P h).re_inner_starProjection_nonneg⟩

/-- The second moment of `S` in a state is at most `q` times the first. -/
theorem second (H : States P σ) {ι : Type} [Fintype ι] {w : OrthonormalBasis ι 𝕜 E} {s : ι → ℝ} (hw : Eigen (tests P) w s)
    (y : Sets N q) : ∑ l, form (σ y) (w l) * s l ^ 2 ≤ q * tr (tests P * σ y) := by
  obtain ⟨b, μ, hb⟩ := exists_eigen (H.pos y).isSymmetric
  simp only [hb.form_eq, sum_mul]
  rw [sum_comm, hb.tr_mul, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : μ k = 0
  · simp [hk]
  have e1 : ∑ l, μ k * ‖⟪b k, w l⟫_𝕜‖ ^ 2 * s l ^ 2 = μ k * ‖tests P (b k)‖ ^ 2 := by
    rw [← w.sum_sq_norm_inner_left, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [(tests_pos P).isSymmetric, hw l, inner_smul_right, norm_mul, mul_pow, norm_ofReal, sq_abs]
    ring
  have zero (j) (hj : j ∉ y.1) : (P j).starProjection (b k) = 0 :=
    (P j).starProjection_apply_eq_zero_iff.2 (hb.mem (H.orth y j hj) hk)
  have e2 : tests P (b k) = ∑ h ∈ y.1, (P h).starProjection (b k) := by
    rw [tests, LinearMap.sum_apply]
    exact (sum_subset (subset_univ _) fun j _ hj => zero j hj).symm
  have e3 : form (tests P) (b k) = ∑ h ∈ y.1, ‖(P h).starProjection (b k)‖ ^ 2 := by
    rw [tests, form_sum]
    simp only [form_proj]
    exact (sum_subset (subset_univ _) fun j _ hj => by simp [zero j hj]).symm
  have e4 := norm_sum_sq y.1 fun h => (P h).starProjection (b k)
  rw [y.2] at e4
  rw [e1, e2, e3, mul_left_comm]
  exact mul_le_mul_of_nonneg_left e4 (hb.nonneg (H.pos y) k)

/-- The count at each `ε`. -/
theorem room_le (H : States P σ) (hq0 : 0 < q) (hq : q ≤ N) {c ε : ℝ} (hε : 0 < ε) (hW : 0 < tr (∑ y, σ y))
    (hg : tr (tests P * ∑ y, σ y) = c * tr (∑ y, σ y)) (Q : Submodule 𝕜 E) (hQ : ∀ y u, σ y u ∈ Q) {Z : ℝ} (hZ : 0 < Z)
    (h : ∑ j, (finrank 𝕜 (P j) : ℝ) + ε * finrank 𝕜 Q ≤ Z) : room N q (tr (∑ y, σ y) / N.choose q) c ε ≤ Z := by
  obtain ⟨hA, he⟩ := H.root' hq (H.mean_mem hW hg).2 hg
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hρ : (∑ y, σ y).IsPositive := LinearMap.isPositive_sum _ fun y _ => H.pos y
  have hQ' (u : E) : (∑ y, σ y) u ∈ Q := by
    rw [LinearMap.sum_apply]; exact Q.sum_mem fun y _ => hQ y u
  obtain ⟨w, s, hw⟩ := exists_eigen (tests_pos P).isSymmetric
  have hs := hw.nonneg (tests_pos P)
  have trS : ∑ l, s l = ∑ j, (finrank 𝕜 (P j) : ℝ) := by
    simp only [← hw.form_self, tests, form_sum, form_proj]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_proj w _
  have h1 : ∑ l, (ε + s l) * ‖Q.starProjection (w l)‖ ^ 2 ≤ Z := by
    refine le_trans ?_ h
    rw [← trS, ← sum_proj w, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    have : ‖Q.starProjection (w l)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((Q.norm_starProjection_apply_le _).trans_eq (w.norm_eq_one l))
    nlinarith [hs l]
  have m0 : ∑ l, form (∑ y, σ y) (w l) = tr (∑ y, σ y) := (tr_eq _ w).symm
  have m1 : ∑ l, form (∑ y, σ y) (w l) * s l = c * tr (∑ y, σ y) := by
    rw [← hg, tr, LinearMap.trace_mul_comm, ← tr, hw.tr_mul]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have m2 : ∑ l, form (∑ y, σ y) (w l) * s l ^ 2 ≤ q * (c * tr (∑ y, σ y)) := by
    rw [← hg, mul_sum, tr_sum, mul_sum]
    simp only [form_sum, sum_mul]
    rw [sum_comm]
    exact sum_le_sum fun y _ => H.second hw y
  have h2 : tr (∑ y, σ y) * Real.log (ε ^ (1 - c / q) * (ε + q) ^ (c / q)) ≤
      ∑ l, form (∑ y, σ y) (w l) * Real.log (ε + s l) := by
    have low := sum_le_sum fun l (_ : l ∈ univ) => mul_le_mul_of_nonneg_left (parabola hε hq' (hs l)) (form_nonneg hρ (w l))
    refine le_trans ?_ low
    have hb := bend_nonneg hε hq'
    set b := (Real.log (ε + q) - Real.log ε - q / (ε + q)) / q ^ 2
    set Λ := Real.log (ε + q) - Real.log ε with hΛ
    have e : ∀ l, form (∑ y, σ y) (w l) * (Real.log ε + s l / q * Λ - s l * (s l - q) * b) =
        Real.log ε * form (∑ y, σ y) (w l) + (Λ / q + q * b) * (form (∑ y, σ y) (w l) * s l) -
          b * (form (∑ y, σ y) (w l) * s l ^ 2) := fun l => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, m0, m1]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hε, Real.log_rpow (by positivity)]
    have := mul_le_mul_of_nonneg_left m2 hb
    have e2 : Real.log (ε + q) = Λ + Real.log ε := by rw [hΛ]; ring
    rw [e2]
    have e3 : tr (∑ y, σ y) * ((1 - c / q) * Real.log ε + c / q * (Λ + Real.log ε)) =
      Real.log ε * tr (∑ y, σ y) + Λ / q * (c * tr (∑ y, σ y)) := by ring
    rw [e3]
    nlinarith
  have := finish hρ hW hA (by positivity) hZ he Q hQ' w (fun l => ε + s l) (fun l => add_pos_of_pos_of_nonneg hε (hs l)) h1 h2
  calc _ = tr (∑ y, σ y) * (ladder N q c / N.choose q) * (ε ^ (1 - c / q) * (ε + q) ^ (c / q)) := by
        rw [room, ladder]; ring
    _ ≤ _ := this

end States
end LowerBounds.FewVectors
