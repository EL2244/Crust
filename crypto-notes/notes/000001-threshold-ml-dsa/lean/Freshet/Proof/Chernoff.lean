import Freshet.Proof.BoundsMore
/-! # Chernoff for bits drawn in turn -/
open Finset
open scoped BigOperators ENNReal NNReal
namespace Freshet.BoundsMore

/-- A sum over the image of a map is a sum over the points. -/
theorem tsum_map_mul {α β : Type} (f : α → β) (p : PMF α) (g : β → ℝ≥0∞) :
    ∑' b, (p.map f) b * g b = ∑' a, p a * g (f a) := by
  classical
  simp only [PMF.map_apply]
  calc ∑' b, (∑' a, if b = f a then p a else 0) * g b
      = ∑' b, ∑' a, (if b = f a then p a * g b else 0) := tsum_congr fun b => by
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun a => by split_ifs <;> simp
    _ = ∑' a, ∑' b, (if b = f a then p a * g b else 0) := ENNReal.tsum_comm
    _ = ∑' a, p a * g (f a) := tsum_congr fun a => by
        rw [tsum_eq_single (f a) (fun b hb => by simp [hb])]; simp

/-- Sums of products swap. -/
theorem tsum_swap_mul {ι κ : Type} (A : ι → ℝ≥0∞) (B : ι → κ → ℝ≥0∞) (g : κ → ℝ≥0∞) :
    (∑' k, (∑' i, A i * B i k) * g k) = ∑' i, A i * ∑' k, B i k * g k := by
  calc (∑' k, (∑' i, A i * B i k) * g k) = ∑' k, ∑' i, A i * B i k * g k := by
        simp_rw [← ENNReal.tsum_mul_right]
    _ = ∑' i, ∑' k, A i * B i k * g k := ENNReal.tsum_comm
    _ = ∑' i, A i * ∑' k, B i k * g k := by simp_rw [← ENNReal.tsum_mul_left, mul_assoc]

/-- The moment of the count of ones. -/
noncomputable def mgfSeq (r : List Bool → NNReal) (hr : ∀ h, r h ≤ 1) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' h, seqLaw r hr n h * ENNReal.ofReal (Real.exp (t * (h.count true : ℝ)))

theorem mgfSeq_le (r : List Bool → NNReal) (hr : ∀ h, r h ≤ 1) (q t : ℝ) (hq : ∀ h, (r h : ℝ) ≤ q) (ht : 0 ≤ t) :
    ∀ n, mgfSeq r hr n t ≤ ENNReal.ofReal ((1 - q + q * Real.exp t) ^ n) := by
  have het : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hq0 : 0 ≤ q := le_trans (NNReal.coe_nonneg _) (hq [])
  have hfac : 0 ≤ 1 - q + q * Real.exp t := by nlinarith
  -- One more bit: the moment grows by at most the factor.
  have step : ∀ h, ∑' b, (PMF.bernoulli (r h) (hr h)) b *
      ENNReal.ofReal (Real.exp (t * ((h ++ [b]).count true : ℝ))) ≤
      ENNReal.ofReal (Real.exp (t * (h.count true : ℝ))) * ENNReal.ofReal (1 - q + q * Real.exp t) := by
    intro h
    have hr1 : r h ≤ 1 := hr h
    have hcT : ((h ++ [true]).count true : ℝ) = (h.count true : ℝ) + 1 := by simp
    have hcF : ((h ++ [false]).count true : ℝ) = (h.count true : ℝ) := by simp
    rw [tsum_fintype, Fintype.sum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply, cond_true, cond_false, hcT, hcF]
    rw [← ENNReal.ofReal_coe_nnreal (p := r h), ← ENNReal.ofReal_coe_nnreal (p := 1 - r h), NNReal.coe_sub hr1,
      NNReal.coe_one]
    have hr0 : (0 : ℝ) ≤ r h := NNReal.coe_nonneg _
    have hr1' : (r h : ℝ) ≤ 1 := by exact_mod_cast hr1
    have hx := Real.exp_nonneg (t * (h.count true : ℝ))
    have hx1 := Real.exp_nonneg (t * ((h.count true : ℝ) + 1))
    rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg hr0 hx1) (mul_nonneg (by linarith) hx), ← ENNReal.ofReal_mul hx]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add, mul_one, Real.exp_add]
    have hrq := hq h
    nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (mul_nonneg (sub_nonneg.mpr het) hx)]
  intro n
  induction n with
  | zero =>
    simp [mgfSeq, seqLaw, tsum_eq_single ([] : List Bool)]
  | succ n ih =>
    unfold mgfSeq
    simp only [seqLaw, PMF.bind_apply]
    rw [tsum_swap_mul]
    simp only [tsum_map_mul]
    calc (∑' h, seqLaw r hr n h * ∑' b, (PMF.bernoulli (r h) (hr h)) b *
          ENNReal.ofReal (Real.exp (t * ((h ++ [b]).count true : ℝ))))
        ≤ ∑' h, seqLaw r hr n h * (ENNReal.ofReal (Real.exp (t * (h.count true : ℝ))) *
          ENNReal.ofReal (1 - q + q * Real.exp t)) := ENNReal.tsum_le_tsum fun h => by gcongr; exact step h
      _ = mgfSeq r hr n t * ENNReal.ofReal (1 - q + q * Real.exp t) := by
          unfold mgfSeq; rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun h => by ring
      _ ≤ ENNReal.ofReal ((1 - q + q * Real.exp t) ^ n) * ENNReal.ofReal (1 - q + q * Real.exp t) :=
          by gcongr
      _ = ENNReal.ofReal ((1 - q + q * Real.exp t) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hfac n), pow_succ]

end Freshet.BoundsMore

namespace Freshet.BoundsMore
open scoped ENNReal NNReal

/-- At the best point `t`, the bound of Markov on the moment is `exp(-D(a ‖ q))` a view. -/
theorem best_point (q a : ℝ) (hq0 : 0 < q) (hqa : q < a) (ha1 : a < 1) :
    let t := Real.log (a * (1 - q) / (q * (1 - a)))
    0 ≤ t ∧ Real.exp (-(t * a)) * (1 - q + q * Real.exp t) = Real.exp (-coinDiv a q) := by
  intro t
  have ha0 : 0 < a := lt_trans hq0 hqa
  have h1q : 0 < 1 - q := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hpos : 0 < a * (1 - q) / (q * (1 - a)) := by positivity
  refine ⟨Real.log_nonneg ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · have hX : 1 - q + q * Real.exp t = (1 - q) / (1 - a) := by
      simp only [t]; rw [Real.exp_log hpos]; field_simp; ring
    have hXpos : 0 < (1 - q) / (1 - a) := by positivity
    rw [hX, ← Real.exp_log hXpos, ← Real.exp_add]
    congr 1
    simp only [t, coinDiv]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring

theorem viewsChernoff_core : ViewsChernoff := by
  intro r hr q a V hq0 hqa ha1 hq
  obtain ⟨ht, hbest⟩ := best_point q a hq0 hqa ha1
  set t := Real.log (a * (1 - q) / (q * (1 - a)))
  have hq1 : q < 1 := lt_trans hqa ha1
  have hfac : 0 ≤ 1 - q + q * Real.exp t := by nlinarith [Real.one_le_exp ht]
  set S : Set (List Bool) := {h | a * V ≤ (h.count true : ℝ)}
  have hmk : (seqLaw r hr V).toOuterMeasure S ≤
      ENNReal.ofReal (Real.exp (-(t * (a * V)))) * mgfSeq r hr V t := by
    rw [PMF.toOuterMeasure_apply, mgfSeq, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun h => ?_
    by_cases hS : h ∈ S
    · rw [Set.indicator_of_mem hS]
      have : 1 ≤ Real.exp (-(t * (a * V))) * Real.exp (t * (h.count true : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by have := mul_le_mul_of_nonneg_left (show a * V ≤ (h.count true : ℝ) from hS) ht; linarith)
      calc seqLaw r hr V h = seqLaw r hr V h * 1 := (mul_one _).symm
        _ ≤ seqLaw r hr V h * ENNReal.ofReal (Real.exp (-(t * (a * V))) * Real.exp (t * (h.count true : ℝ))) := by
            gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal this
        _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
    · rw [Set.indicator_of_notMem hS]; exact bot_le
  have hall : (seqLaw r hr V).toOuterMeasure S ≤
      ENNReal.ofReal (Real.exp (-(t * (a * V))) * (1 - q + q * Real.exp t) ^ V) := by
    refine hmk.trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    gcongr
    exact mgfSeq_le r hr q t hq ht V
  have heq : Real.exp (-(t * (a * V))) * (1 - q + q * Real.exp t) ^ V = Real.exp (-(V * coinDiv a q)) := by
    rw [show -(t * (a * V)) = V * (-(t * a)) by ring, Real.exp_nat_mul, ← mul_pow, hbest, ← Real.exp_nat_mul]
    ring_nf
  rw [heq] at hall
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hall

theorem forkViews_core : ForkViews := by
  intro Ω _ J w p ε δ a V r hr hJ hδ hw hw1 hp hmean hrdef hqa ha1
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hq : ∀ h, (r h : ℝ) ≤ 1 / J + δ + (J - 1) * ε / δ := fun h => by
    rw [hrdef h]; exact mean_chance Ω J (w h) (p h) ε δ (hw h) (hw1 h) (hp h) hδ hJ (hmean h)
  have hq0 : 0 < 1 / (J : ℝ) + δ + (J - 1) * ε / δ := by
    have hm0 : 0 ≤ mean (w []) (fun ω => ∑ j, ∑ j', if j = j' then 0 else p [] ω j * p [] ω j') :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw [] ω) (ne_sum_nonneg (p [] ω) fun j => (hp [] ω j).1)
    have h1 : 0 ≤ (J : ℝ) * ((J - 1) * ε) := by have := (hmean []); nlinarith
    have h2 : 0 ≤ ((J : ℝ) - 1) * ε := (mul_nonneg_iff_of_pos_left hJ').mp h1
    have h3 : 0 ≤ ((J : ℝ) - 1) * ε / δ := div_nonneg h2 hδ.le
    have h4 : 0 < 1 / (J : ℝ) + δ := by positivity
    linarith
  exact viewsChernoff_core r hr _ a V hq0 hqa ha1 hq

end Freshet.BoundsMore
