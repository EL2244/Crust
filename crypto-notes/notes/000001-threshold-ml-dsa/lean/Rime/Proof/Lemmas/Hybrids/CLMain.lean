import Rime.Proof.Lemmas.Hybrids.CLStep3
import Rime.Proof.Lemmas.Hybrids.CMThm1

open Finset Matrix

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000

def itZ (cut : ℕ → ℤ) (a : Array ℤ) : ℕ → Array ℤ × ℤ × Bool
  | 0 => (a, 0, true)
  | n + 1 =>
    let s := itZ cut a n
    let o := stepZ cut (49 - n) s.1
    (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)

lemma foldl_it (cut : ℕ → ℤ) (a : Array ℤ) : ∀ n,
    (List.range n).foldl (fun (s : Array ℤ × ℤ × Bool) i =>
      let o := stepZ cut (49 - i) s.1
      (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (a, 0, true) = itZ cut a n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_it cut a n]; rfl

lemma logMgf_eq (cut : ℕ → ℤ) (a : Array ℤ) :
    logMgf cut a = ((itZ cut a 48).2.1, (itZ cut a 48).2.2) := by
  unfold logMgf; rw [foldl_it]

lemma flags_of (cut : ℕ → ℤ) (a : Array ℤ) : ∀ n, (itZ cut a n).2.2 = true →
    ∀ i < n, (stepZ cut (49 - i) (itZ cut a i).1).2.2 = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [itZ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact flags_of cut a n h.1 i hi
    · exact h.2

lemma sum_of (cut : ℕ → ℤ) (a : Array ℤ) : ∀ n,
    (itZ cut a n).2.1 = ∑ i ∈ range n, (stepZ cut (49 - i) (itZ cut a i).1).2.1
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sum_of cut a n]; rfl

lemma sum_sq_icc : ∑ k ∈ Icc 2 49, ((k - 1 : ℕ) : ℝ) ^ 2 = 38024 := by
  have : ∑ k ∈ Icc 2 49, ((k - 1) ^ 2 : ℕ) = 38024 := by decide
  exact_mod_cast this

theorem logMgf_sound : LogMgfSound := by
  intro cut a b hcut h
  rw [logMgf_eq, Prod.mk.injEq] at h
  obtain ⟨hb, hf⟩ := h
  set A : ℕ → Array ℤ := fun n => (itZ cut a n).1 with hA
  have hstepA : ∀ k, 2 ≤ k → k ≤ 49 → (stepZ cut k (A (49 - k))).1 = A (49 - (k - 1)) := by
    intro k h2 h49
    simp only [hA]
    rw [show 49 - (k - 1) = (49 - k) + 1 by omega]
    simp only [itZ]
    rw [show 49 - (49 - k) = k by omega]
  have hflagA : ∀ k, 2 ≤ k → k ≤ 49 → (stepZ cut k (A (49 - k))).2.2 = true := by
    intro k h2 h49
    have := flags_of cut a 48 hf (49 - k) (by omega)
    rwa [show 49 - (49 - k) = k by omega] at this
  have hr : ∀ k, 2 ≤ k → k ≤ 49 →
      ((List.range 127).all fun i => decide (|(A (49 - k)).getD (i + 1) 0| ≤ LIMIT)) = true ∧
        uOf cut k (A (49 - k)) ≤ 8 * ONE := by
    intro k h2 h49
    have := hflagA k h2 h49
    simpa only [stepZ_eq, Bool.and_eq_true, decide_eq_true_eq] using this
  have main := thm1 (fun k => toR (2 ^ 30) (A (49 - k)))
    (fun k => (uOf cut k (A (49 - k)) : ℝ) / 2 ^ 30)
    (fun k => (scOf cut k (A (49 - k)) : ℝ) * (257 - k : ℕ) / 2 ^ 31)
    (fun k => (((stepZ cut k (A (49 - k))).2.1 : ℝ) + (k - 1 : ℕ) ^ 2) / 2 ^ 30)
    (fun k => SA_toR _ _) (fun k => toR_zero _ _)
    (fun k hk c hc j hj => by
      have hk' := Finset.mem_Icc.1 hk
      rw [← toR_eOf (hr k hk'.1 hk'.2).1]
      exact hU_step cut k (by omega) _ (hcut _) c hc j hj)
    (fun k hk => by
      have hk' := Finset.mem_Icc.1 hk
      refine ⟨div_nonneg (by exact_mod_cast uOf_nonneg cut k (by omega) _ (hcut _)) (by positivity), ?_⟩
      exact theta_step cut k hk'.1 hk'.2 _ (hcut _) (hr k hk'.1 hk'.2).2)
    (fun k hk c hc => by
      have hk' := Finset.mem_Icc.1 hk
      have := step_ineq cut k hk'.1 hk'.2 (A (49 - k)) (hflagA k hk'.1 hk'.2) c hc
      rwa [hstepA k hk'.1 hk'.2] at this)
  simp only [show 49 - 49 = 0 from rfl, hA, itZ] at main
  refine main.trans (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_sq_icc, ← hb, sum_of cut a 48]
  congr 1
  push_cast
  congr 1
  refine Finset.sum_nbij' (fun k => 49 - k) (fun i => 49 - i) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show 49 - (49 - k) = k by omega]

end Rime.Lemmas.Hybrids.C
