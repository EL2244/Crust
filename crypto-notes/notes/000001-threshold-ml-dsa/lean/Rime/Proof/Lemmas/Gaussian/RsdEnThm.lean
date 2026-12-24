import Rime.Proof.Lemmas.Gaussian.RsdEnKC

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr ONE stepZ psiZ square ext)

lemma shr_nonneg {x : ℤ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ shr x k := Int.ediv_nonneg hx (by positivity)

lemma foldl_pos_mem {α : Type} (f : ℤ → α → ℤ) :
    ∀ (l : List α), (∀ p a, a ∈ l → 0 ≤ p → 0 ≤ f p a) → ∀ p : ℤ, 0 ≤ p → 0 ≤ l.foldl f p := by
  intro l
  induction l with
  | nil => intro _ p hp; simpa using hp
  | cons a l ih =>
    intro hf p hp
    exact ih (fun p b hb hp => hf p b (List.mem_cons_of_mem _ hb) hp) _ (hf p a (List.mem_cons_self) hp)

lemma psiZ_nonneg (u : ℤ) : 0 ≤ psiZ u := by
  unfold psiZ
  refine foldl_pos_mem _ _ (fun p i hi hp => ?_) _ (by unfold ONE; norm_num)
  have hi' : ∃ a : ℕ, a < 24 ∧ i = (a : ℤ) := by simpa using hi
  obtain ⟨a, ha, rfl⟩ := hi'
  have hx : 0 ≤ shr (u * u) 30 + 1 := by have := shr_nonneg (mul_self_nonneg u) 30; omega
  have hA : 0 ≤ shr ((shr (u * u) 30 + 1) * p) 30 + 1 := by
    have := shr_nonneg (mul_nonneg hx hp) 30; omega
  have hd : (0 : ℤ) < (2 * ((24 : ℤ) - (a : ℤ)) + 1) * (2 * (24 - (a : ℤ)) + 2) := by
    have : (a : ℤ) < 24 := by exact_mod_cast ha
    have h0 : (0 : ℤ) ≤ (a : ℤ) := by positivity
    nlinarith
  have hB : (0 : ℤ) ≤ 2 ^ 40 / ((2 * ((24 : ℤ) - (a : ℤ)) + 1) * (2 * (24 - (a : ℤ)) + 2)) + 1 := by
    have := Int.ediv_nonneg (show (0 : ℤ) ≤ 2 ^ 40 by positivity) hd.le; omega
  have := shr_nonneg (mul_nonneg hA hB) 40
  simp only
  unfold ONE; omega

lemma square_zero_nonneg (a : Array ℤ) : 0 ≤ square a 0 := by
  unfold square; exact Finset.sum_nonneg fun i _ => by simp only [add_zero]; exact mul_self_nonneg _

lemma inc_nonneg (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 256) (ps E : ℤ) (hps : 0 ≤ ps) (hE : 0 ≤ E) :
    0 ≤ ((k : ℤ) - 1) * (shr ((shr (2 * ps * ((2 : ℤ) ^ 40 / (256 - k + 1) + 1)) 40 + 1) * E) 60 + 1) := by
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℤ) ≤ 256 := by exact_mod_cast hk'
  have hD : (0 : ℤ) ≤ (2 : ℤ) ^ 40 / (256 - k + 1) + 1 := by
    have := Int.ediv_nonneg (show (0 : ℤ) ≤ 2 ^ 40 by positivity) (show (0 : ℤ) ≤ 256 - k + 1 by omega); omega
  have hs1 := shr_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) hps) hD) 40
  have hs2 := shr_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ shr (2 * ps * ((2 : ℤ) ^ 40 / (256 - k + 1) + 1)) 40 + 1) hE) 60
  exact mul_nonneg (by omega) (by omega)

lemma stepZ_inc_nonneg (cut : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 256) (a : Array ℤ) :
    0 ≤ (stepZ cut k a).2.1 := by
  unfold stepZ
  exact inc_nonneg k hk hk' _ _ (psiZ_nonneg _) (square_zero_nonneg _)

lemma logMgfW_nonneg (W : ℕ) (hW : W ≤ 256) (cut : ℕ → ℤ) (a : Array ℤ) : 0 ≤ (logMgfW W cut a).1 := by
  unfold logMgfW
  simp only
  suffices h : ∀ (l : List ℕ), (∀ i ∈ l, i < W - 1) → ∀ s : Array ℤ × ℤ × Bool, 0 ≤ s.2.1 →
      0 ≤ (l.foldl (fun (s : Array ℤ × ℤ × Bool) i =>
        ((stepZ cut (W - i) s.1).1, s.2.1 + (stepZ cut (W - i) s.1).2.1, s.2.2 && (stepZ cut (W - i) s.1).2.2)) s).2.1 by
    exact h _ (fun i hi => by simpa using hi) _ le_rfl
  intro l
  induction l with
  | nil => intro _ s hs; simpa using hs
  | cons i l ih =>
    intro hl s hs
    simp only [List.foldl_cons]
    refine ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ ?_
    have hi := hl i List.mem_cons_self
    have := stepZ_inc_nonneg cut (W - i) (by omega) (by omega) s.1
    simp only; linarith

end Rime.Lemmas.Energy
