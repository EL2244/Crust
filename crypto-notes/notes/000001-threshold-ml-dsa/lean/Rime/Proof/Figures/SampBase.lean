import Rime.Proof.Figures.Defs
import Rime.Proof.Functions
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Function MeasureTheory
open scoped ENNReal
variable {α β : Type}

theorem sum_moment_le {a : ℝ} (ha : 1 < a) (p q : α → ℝ≥0∞) (hq : ∀ x, q x ≠ ⊤) (hQ : ∑' x, q x ≠ ⊤) :
    (∑' x, p x) ^ a * (∑' x, q x) ^ (1 - a) ≤ ∑' x, p x ^ a * q x ^ (1 - a) := by
  have a0 : 0 < a := by linarith
  by_cases h : ∃ x, q x = 0 ∧ p x ≠ 0
  · obtain ⟨x, h0, h1⟩ := h
    refine le_top.trans (le_of_eq (Eq.symm (ENNReal.tsum_eq_top_of_eq_top ⟨x, ?_⟩)))
    rw [h0, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top]
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 h1) a0.le).ne'
  push Not at h
  let : MeasurableSpace α := ⊤
  have hc : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure α) hc
    (f := fun x => (p x ^ a * q x ^ (1 - a)) ^ (1 / a)) (g := fun x => q x ^ ((a - 1) / a))
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at key
  have e1 : ∀ x, (p x ^ a * q x ^ (1 - a)) ^ (1 / a) * q x ^ ((a - 1) / a) = p x := fun x => by
    by_cases h0 : q x = 0
    · rw [h x h0, ENNReal.zero_rpow_of_pos a0, zero_mul, ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ h0 (hq x), mul_one_div_cancel a0.ne', ENNReal.rpow_one,
        show (1 - a) * (1 / a) + (a - 1) / a = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
  have e2 : ∀ x, ((p x ^ a * q x ^ (1 - a)) ^ (1 / a)) ^ a = p x ^ a * q x ^ (1 - a) := fun x => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel a0.ne', ENNReal.rpow_one]
  have a1 : a - 1 ≠ 0 := by linarith
  have e3 : ∀ x, (q x ^ ((a - 1) / a)) ^ (a / (a - 1)) = q x := fun x => by
    rw [← ENNReal.rpow_mul, show (a - 1) / a * (a / (a - 1)) = 1 by field_simp, ENNReal.rpow_one]
  simp only [e1, e2, e3] at key
  set S := ∑' x, p x ^ a * q x ^ (1 - a)
  set Q := ∑' x, q x
  by_cases hQ0 : Q = 0
  · have : ∑' x, p x = 0 := ENNReal.tsum_eq_zero.2 fun x => h x (ENNReal.tsum_eq_zero.1 hQ0 x)
    rw [this, ENNReal.zero_rpow_of_pos a0, zero_mul]; exact zero_le
  calc (∑' x, p x) ^ a * Q ^ (1 - a) ≤ (S ^ (1 / a) * Q ^ (1 / (a / (a - 1)))) ^ a * Q ^ (1 - a) := by gcongr
    _ = S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ hQ0 hQ, one_div_mul_cancel a0.ne', ENNReal.rpow_one,
        show 1 / (a / (a - 1)) * a + (1 - a) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]

theorem map_fiber (p : PMF α) (f : α → β) (y : β) : p.map f y = ∑' x : {x // f x = y}, p x := by
  rw [PMF.map_apply, show (∑' x : {x // f x = y}, p x) = ∑' x : ({x | f x = y} : Set α), p x from rfl, _root_.tsum_subtype]
  refine tsum_congr fun x => ?_
  by_cases h : f x = y <;> simp [Set.indicator, h, eq_comm]

theorem moment_map_le {a : ℝ} (ha : 1 < a) (p q : PMF α) (f : α → β) : moment a (p.map f) (q.map f) ≤ moment a p q := by
  unfold moment
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq fun x => p x ^ a * q x ^ (1 - a), ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [map_fiber, map_fiber]
  exact sum_moment_le ha _ _ (fun x => q.apply_ne_top _) (by rw [← map_fiber]; exact PMF.apply_ne_top _ _)

theorem eq_unif [Fintype α] [Nonempty α] {p : PMF α} (h : ∀ x y, p x = p y) : p = unif α := by
  ext x
  have := p.tsum_coe
  rw [tsum_fintype, sum_congr rfl fun y _ => h y x, sum_const, card_univ, nsmul_eq_mul] at this
  rw [PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)

theorem unif_restrict {ι ι' : Type} [Fintype (ι → β)] [Fintype (ι' → β)] [Nonempty β] {e : ι' → ι} (he : Injective e) :
    (unif (ι → β)).map (· ∘ e) = unif (ι' → β) := by
  refine eq_unif fun b b' => ?_
  let σ (ω : ι → β) (i : ι) : β := if h : ∃ j, e j = i then Equiv.swap (b h.choose) (b' h.choose) (ω i) else ω i
  have hσ : Involutive σ := fun ω => funext fun i => by simp only [σ]; split_ifs <;> simp
  have hs : ∀ ω j, σ ω (e j) = Equiv.swap (b j) (b' j) (ω (e j)) := fun ω j => by
    have h : ∃ k, e k = e j := ⟨j, rfl⟩
    simp only [σ, dif_pos h, he h.choose_spec]
  conv_lhs => rw [← unif_map_invol hσ, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω => ?_
  suffices h : b = ((· ∘ e) ∘ σ) ω ↔ b' = ω ∘ e by simp only [h]
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at this; exact this.symm
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [← this, Equiv.swap_apply_right]

theorem unif_map_bij [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (h : Bijective f) :
    (unif α).map f = unif β := unif_map_equiv (Equiv.ofBijective f h)

theorem samp_pair_apply (p : PMF α) (q : PMF β) (x : α × β) :
    (do pure (← p, ← q) : PMF (α × β)) x = p x.1 * q x.2 := by
  show (p.bind fun a => q.bind fun b => PMF.pure (a, b)) x = _
  rw [PMF.bind_apply, tsum_eq_single x.1 (fun a ha => by
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 (fun b => by
      rw [PMF.pure_apply, if_neg (fun h => ha (by rw [h]))]; simp), mul_zero])]
  rw [PMF.bind_apply, tsum_eq_single x.2 (fun b hb => by rw [PMF.pure_apply, if_neg (fun h => hb (by rw [h])), mul_zero])]
  simp
end Rime.Constants
