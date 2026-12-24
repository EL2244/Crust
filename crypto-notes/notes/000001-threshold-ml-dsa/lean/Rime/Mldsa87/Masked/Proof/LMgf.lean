import Rime.Mldsa87.Masked.Proof.LStep
import Rime.Proof.Lemmas.Gaussian.RsdEnKC
open Finset Matrix
namespace Rime.Mldsa87.MaskedForm.Line
open Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000
variable (W : ℕ) (cut : ℕ → ℤ) (a : Array ℤ)

def state : ℕ → Array ℤ × ℤ × Bool
  | 0 => (a, 0, true)
  | n + 1 => let s := state n; let o := stepZ cut (W - n) s.1; (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)
theorem foldl_state : ∀ n, (List.range n).foldl (fun (s : Array ℤ × ℤ × Bool) i =>
      let o := stepZ cut (W - i) s.1
      (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (a, 0, true) = state W cut a n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_state n]; rfl
theorem logMgfW_state : logMgfW W cut a = ((state W cut a (W - 1)).2.1, (state W cut a (W - 1)).2.2) := by
  unfold logMgfW; rw [foldl_state]
theorem flags_of : ∀ n, (state W cut a n).2.2 = true → ∀ i < n, (stepZ cut (W - i) (state W cut a i).1).2.2 = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [state, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact flags_of n h.1 i hi
    · exact h.2
theorem sum_of : ∀ n, (state W cut a n).2.1 = ∑ i ∈ range n, (stepZ cut (W - i) (state W cut a i).1).2.1
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sum_of n]; rfl
theorem sum_sq_le (hW : W ≤ 64) : ∑ k ∈ Icc 2 W, ((k - 1 : ℕ) : ℝ) ^ 2 ≤ 85344 := by
  have e : ∑ k ∈ Icc 2 64, ((k - 1) ^ 2 : ℕ) = 85344 := by decide
  have : ∑ k ∈ Icc 2 W, ((k - 1) ^ 2 : ℕ) ≤ 85344 := e ▸ sum_le_sum_of_subset (Icc_subset_Icc_right hW)
  exact_mod_cast this

variable {W cut a}
theorem logMgf_sound (h1 : 1 ≤ W) (hW : W ≤ 64) (hcut : ∀ i, 0 ≤ cut i) (hf : (logMgfW W cut a).2 = true) :
    avgB W (fun c => Real.exp (Q (toR (2 ^ 30) a) (cR c))) ≤ Real.exp (((logMgfW W cut a).1 + 85344) / 2 ^ 30) := by
  rw [logMgfW_state] at hf ⊢
  dsimp only at hf ⊢
  set A : ℕ → Array ℤ := fun n => (state W cut a n).1 with hA
  have hstepA : ∀ k, 2 ≤ k → k ≤ W → (stepZ cut k (A (W - k))).1 = A (W - (k - 1)) := by
    intro k h2 hk
    simp only [hA]
    rw [show W - (k - 1) = (W - k) + 1 by omega]
    simp only [state]
    rw [show W - (W - k) = k by omega]
  have hflagA : ∀ k, 2 ≤ k → k ≤ W → (stepZ cut k (A (W - k))).2.2 = true := by
    intro k h2 hk
    have := flags_of W cut a (W - 1) hf (W - k) (by omega)
    rwa [show W - (W - k) = k by omega] at this
  have hr : ∀ k, 2 ≤ k → k ≤ W →
      ((List.range 127).all fun i => decide (|(A (W - k)).getD (i + 1) 0| ≤ LIMIT)) = true ∧
        uOf cut k (A (W - k)) ≤ 8 * ONE := by
    intro k h2 hk
    have := hflagA k h2 hk
    simpa only [stepZ_eq, Bool.and_eq_true, decide_eq_true_eq] using this
  have main := thm1 h1 (by omega) (fun k => toR (2 ^ 30) (A (W - k)))
    (fun k => (uOf cut k (A (W - k)) : ℝ) / 2 ^ 30)
    (fun k => (scOf cut k (A (W - k)) : ℝ) * (257 - k : ℕ) / 2 ^ 31)
    (fun k => (((stepZ cut k (A (W - k))).2.1 : ℝ) + (k - 1 : ℕ) ^ 2) / 2 ^ 30)
    (fun k => SA_toR _ _) (fun k => toR_zero _ _)
    (fun k hk c hc j hj => by
      have hk' := Finset.mem_Icc.1 hk
      rw [← toR_eOf (hr k hk'.1 hk'.2).1]
      exact hU_step cut k (by omega) _ (hcut _) c hc j hj)
    (fun k hk => by
      have hk' := Finset.mem_Icc.1 hk
      refine ⟨div_nonneg (by exact_mod_cast uOf_nonneg cut k (by omega) _ (hcut _)) (by positivity), ?_⟩
      exact theta_step cut k hk'.1 (by omega) _ (hcut _) (hr k hk'.1 hk'.2).2)
    (fun k hk c hc => by
      have hk' := Finset.mem_Icc.1 hk
      have := step_ineq cut k hk'.1 (by omega) (A (W - k)) (hflagA k hk'.1 hk'.2) c hc
      rwa [hstepA k hk'.1 hk'.2] at this)
  simp only [Nat.sub_self, hA, state] at main
  refine main.trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_of W cut a (W - 1)]
  refine div_le_div_of_nonneg_right (add_le_add (le_of_eq ?_) (sum_sq_le W hW)) (by positivity)
  push_cast
  refine Finset.sum_nbij' (fun k => W - k) (fun i => W - i) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro i hi; simp only [Finset.mem_range] at hi; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show W - (W - k) = k by omega]
end Rime.Mldsa87.MaskedForm.Line
