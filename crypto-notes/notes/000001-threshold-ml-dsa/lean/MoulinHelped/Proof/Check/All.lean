import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Majority.Check.Top
import MoulinHelped.Model.Check
import MoulinHelped.Proof.Check.Fit
import MoulinHelped.Proof.Check.Num
import MoulinHelped.Proof.Check.Roots
import MoulinHelped.Proof.Check.Sized
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Check
open Classical Finset Moulin.Proof
open Common (q)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open Common (mean)
open Moulin.Base (mean_mono mean_add mean_const mean_le)
open scoped ENNReal
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem mean_coin8 {Z : Finset Kq} {n : ℕ} (h : #Z ≤ n) :
    mean (unif Kq) (fun s => if s ∈ Z then 1 else 0) ≤ (n : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
  rw [Check.mean_flat_mem, card_F8, Nat.cast_pow]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
theorem wide_zero : wide (0 : Vals) = 0 := map_zero wideHom
theorem sound : Sound := by
  intro G t v l ht hp hlen n e hn1 hn2 hw τ₂ τ₄
  have hS := Task.sized t ht
  have hk := hS.2.2.2
  have h1 : 0 < t.plan.k1 := hS.2.1.1
  let i {K : Type} (Z : Finset K) (r : K) : ℝ≥0∞ := if r ∈ Z then 1 else 0
  rcases hw with hf | hw
  · calc _ ≤ mean (unif Kp) (fun r₀ => mean (unif Kq) fun s =>
          mean (unif Kp) fun r₁ => mean (unif Kp) fun r₂ =>
          i (t.plan.Bad0 v l) r₀ + i (t.plan.Bad1 v l r₀ (τ₂ r₀ s)) r₁ +
            i (t.plan.Bad2 v l r₀ (τ₂ r₀ s) r₁ (τ₄ r₀ s r₁)) r₂) := by
          refine mean_mono _ fun r₀ _ => mean_mono _ fun s _ => mean_mono _ fun r₁ _ => mean_mono _ fun r₂ _ => ?_
          split_ifs with hq
          · rcases Plan.bad_of_pass v r₀ (τ₂ r₀ s) r₁ (τ₄ r₀ s r₁) r₂ hf hq.1 with h | h | h
            · exact (if_pos h).ge.trans (le_self_add.trans le_self_add)
            · exact (if_pos h).ge.trans (le_add_self.trans le_self_add)
            · exact (if_pos h).ge.trans le_add_self
          · exact zero_le
      _ ≤ (l.length : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((2 * t.plan.k1 - 2 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 +
          ((2 * t.plan.k2 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((0 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
          simp only [mean_add, mean_const, Nat.cast_zero, ENNReal.zero_div, add_zero]
          refine add_le_add (add_le_add (Check.mean_coin (Plan.card_bad0 hS v hp)) ?_) ?_
          · exact mean_le _ fun r₀ _ => mean_le _ fun s _ =>
              Check.mean_coin (Plan.card_bad1 hS v r₀ _)
          · exact mean_le _ fun r₀ _ => mean_le _ fun s _ => mean_le _ fun r₁ _ =>
              Check.mean_coin (Plan.card_bad2 hS v r₀ _ r₁ _)
      _ ≤ _ := check_error hlen (by omega) (Nat.zero_le _)
  rcases hw with ⟨k, hk4, hne⟩ | ⟨k, hk8, hne⟩
  · have hr : (∃ k < n.1, (e k).1 ≠ 0) ∨ ∃ c < 8, (e (n.1 + c)).1 ≠ 0 := by
      by_cases hkn : k < n.1
      · exact .inl ⟨k, hkn, hne⟩
      · exact .inr ⟨k - n.1, by omega, by rwa [show n.1 + (k - n.1) = k by omega]⟩
    let Z : Finset Kp := {r | (wide (fitSum n (r, 0) e)).1 = 0}
    calc _ ≤ mean (unif Kp) (fun r₀ => mean (unif Kq) fun s =>
          mean (unif Kp) fun r₁ => mean (unif Kp) fun r₂ => i Z r₀) := by
          refine mean_mono _ fun r₀ _ => mean_mono _ fun s _ => mean_mono _ fun r₁ _ => mean_mono _ fun r₂ _ => ?_
          split_ifs with hq
          · refine (if_pos (Chk.mem_all.2 ?_)).ge
            have := congrArg (fun x => (wide x).1) hq.2
            simp only [wide_zero, Prod.fst_zero] at this
            rw [fitSum_fst] at this ⊢
            exact this
          · exact zero_le
      _ ≤ ((n.1 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((0 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 +
          ((0 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((0 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
          simp only [mean_const, Nat.cast_zero, ENNReal.zero_div, add_zero]
          exact Check.mean_coin (fitSum_roots4 n 0 e hr)
      _ ≤ _ := check_error hn1 (by omega) (Nat.zero_le _)
  · have hr : (∃ k < n.2, (e k).2 ≠ 0) ∨ ∃ c < 16, (e (n.2 + c)).2 ≠ 0 := by
      by_cases hkn : k < n.2
      · exact .inl ⟨k, hkn, hne⟩
      · exact .inr ⟨k - n.2, by omega, by rwa [show n.2 + (k - n.2) = k by omega]⟩
    let Z : Finset Kq := {s | (wide (fitSum n (0, s) e)).2 = 0}
    calc _ ≤ mean (unif Kp) (fun r₀ => mean (unif Kq) fun s =>
          mean (unif Kp) fun r₁ => mean (unif Kp) fun r₂ => i Z s) := by
          refine mean_mono _ fun r₀ _ => mean_mono _ fun s _ => mean_mono _ fun r₁ _ => mean_mono _ fun r₂ _ => ?_
          split_ifs with hq
          · refine (if_pos (Chk.mem_all.2 ?_)).ge
            have := congrArg (fun x => (wide x).2) hq.2
            simp only [wide_zero, Prod.snd_zero] at this
            rw [fitSum_snd] at this ⊢
            exact this
          · exact zero_le
      _ ≤ ((0 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((0 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 +
          ((0 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((n.2 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
          simp only [mean_const, Nat.cast_zero, ENNReal.zero_div, zero_add]
          exact mean_coin8 (fitSum_roots8 n 0 e hr)
      _ ≤ _ := check_error (Nat.zero_le _) (by omega) hn2
theorem complete : Complete := fun _ t v _ ht hp _ h r₀ τ₂ r₁ τ₄ r₂ hτ =>
  ⟨Plan.complete (Task.sized t ht) v hp r₀ τ₂ r₁ τ₄ r₂ h hτ.1 hτ.2, fun n s => map_zero (fitSumHom n (r₀, s))⟩
end MoulinHelped.Check
