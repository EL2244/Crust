import Graupel.Proof.Rejection.Defs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.Num.L4

lemma nrm_eq {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℕ) (hp : 1 ≤ p) (g : α → ℝ)
    (hg : MemLp g (p : ℝ≥0) μ) : nrm μ p g = (eLpNorm g (p : ℝ≥0) μ).toReal := by
  have h0 : ((p : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, ENNReal.coe_eq_zero, Nat.cast_eq_zero]; omega
  rw [hg.eLpNorm_eq_integral_rpow_norm h0 ENNReal.coe_ne_top, ENNReal.toReal_ofReal (by positivity)]
  simp [nrm, one_div]

lemma nrm_sum_le {α κ : Type} [MeasurableSpace α] (μ : Measure α) (p : ℕ) (hp : 1 ≤ p)
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0) μ) :
    nrm μ p (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, nrm μ p (f i) := by
  have e : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by funext y; simp
  have hs : MemLp (∑ i ∈ s, f i) (p : ℝ≥0) μ := memLp_finsetSum' s hf
  have h1 : (1 : ℝ≥0∞) ≤ ((p : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hp
  rw [e, nrm_eq μ p hp _ hs, sum_congr rfl fun i hi => nrm_eq μ p hp _ (hf i hi),
    ← ENNReal.toReal_sum fun i hi => (hf i hi).eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hf i hi).eLpNorm_lt_top.ne)
    (eLpNorm_sum_le h1)

lemma aRK_succ (d : ℕ → ℝ) (r K : ℕ) :
    aRK d (r + 1) K = ∑ k ∈ range (K + 1), d k ^ 2 * aRK d r (K - k) := by
  unfold aRK
  simp only [mul_sum]
  rw [sum_sigma']
  refine sum_nbij' (fun m => ⟨m 0, Fin.tail m⟩) (fun x => Fin.cons x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have h : ∑ i, m i = K := (mem_piAntidiag.1 hm).1
    rw [Fin.sum_univ_succ] at h
    refine mem_sigma.2 ⟨mem_range.2 (by show m 0 < K + 1; omega), mem_piAntidiag.2 ⟨?_, by simp⟩⟩
    show ∑ i : Fin r, m i.succ = K - m 0
    omega
  · rintro ⟨k, t⟩ hx
    have h1 : k < K + 1 := mem_range.1 (mem_sigma.1 hx).1
    have h2 : ∑ i, t i = K - k := (mem_piAntidiag.1 (mem_sigma.1 hx).2).1
    refine mem_piAntidiag.2 ⟨?_, by simp⟩
    show ∑ i, (Fin.cons k t : Fin (r + 1) → ℕ) i = K
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro m _; simp
  · rintro ⟨k, t⟩ _; simp
  · intro m _; simp [Fin.prod_univ_succ, Fin.tail]

lemma aRK_zero (d : ℕ → ℝ) (K : ℕ) : aRK d 0 K = if K = 0 then 1 else 0 := by
  unfold aRK
  split_ifs with h
  · subst h; simp
  · simp [piAntidiag_empty_of_ne_zero h]

lemma aRK_nonneg (d : ℕ → ℝ) (r K : ℕ) : 0 ≤ aRK d r K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma FrK_low {d : ℕ → ℝ} (hd : ∀ k, k < 4 → d k = 0) (U : Matrix ι ι ℝ) {r K : ℕ} (h : K < 4 * r) :
    FrK d U r K = 0 := by
  have hz : ∀ S ∈ powersetCard r (univ : Finset ι), ∀ x, chaos S K (dS d S) x = 0 := by
    intro S hS x
    refine sum_eq_zero fun m hm => ?_
    have hc : S.card = r := (mem_powersetCard.1 hS).2
    have hsum : ∑ i ∈ S, m i = K := (mem_piAntidiag.1 hm).1
    have : ∃ i ∈ S, m i < 4 := by
      by_contra hn
      push Not at hn
      have : S.card * 4 ≤ ∑ i ∈ S, m i := card_nsmul_le_sum S m 4 hn
      omega
    obtain ⟨i, hi, hlt⟩ := this
    rw [dS, prod_eq_zero hi (hd _ hlt), zero_mul]
  funext y
  simp [FrK, Pi, rot, Graupel.Rejection.Abstract.average, sum_eq_zero fun S hS => hz S hS _]

end Mldsa.LawG.Num.L4
