import Rime.Mldsa87.Proof.Lemmas.Part3TokDefs
import Rime.Proof.Lemmas.Binding.Defs

open scoped ENNReal Classical

namespace Rime.Lemmas.Tokens
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply)

variable {α β κ : Type}

theorem Ex_bern (p : ℝ≥0∞) (hp : p ≤ 1) (f : Bool → ℝ≥0∞) : Ex (bern p) f = p * f true + (1 - p) * f false := by
  simp [Ex, bern, tsum_fintype, min_eq_left hp]

theorem Ex_mix {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (μ ν : PMF α) (f : α → ℝ≥0∞) :
    Ex (mix p μ ν) f = ENNReal.ofReal p * Ex μ f + ENNReal.ofReal (1 - p) * Ex ν f := by
  rw [mix, Ex_bind, Ex_bern _ (ENNReal.ofReal_le_one.2 h1), ENNReal.ofReal_sub _ h0]
  simp

theorem Ex_single (p : PMF α) (a : α) : Ex p (fun b => if b = a then 1 else 0) = p a := by
  unfold Ex; rw [tsum_eq_single a] <;> simp +contextual

theorem pmf_ext {p q : PMF α} (h : ∀ f, Ex p f = Ex q f) : p = q :=
  PMF.ext fun a => by rw [← Ex_single p, ← Ex_single q, h]

theorem mix_apply {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (μ ν : PMF α) (a : α) :
    mix p μ ν a = ENNReal.ofReal p * μ a + ENNReal.ofReal (1 - p) * ν a := by
  rw [← Ex_single, Ex_mix h0 h1, Ex_single, Ex_single]

theorem mix_bind (p : ℝ) (μ ν : PMF α) (g : α → PMF β) : (mix p μ ν).bind g = mix p (μ.bind g) (ν.bind g) := by
  simp only [mix, PMF.bind_bind]; congr 1; funext b; cases b <;> rfl

theorem Ex_pi_update [Fintype κ] [DecidableEq κ] (μ : κ → PMF α) (k : κ) (p : PMF α) (f : (κ → α) → ℝ≥0∞) :
    Ex (piPMF (Function.update μ k p)) f = Ex p fun t => Ex (piPMF μ) fun ts => f (Function.update ts k t) := by
  have key : ∀ (μ : κ → PMF α) (g : (κ → α) → ℝ≥0∞), Ex (piPMF μ) g =
      ∑' t : α, ∑' r : {j // j ≠ k} → α, μ k t * (∏ j : {j // j ≠ k}, μ j (r j)) *
        g ((Equiv.funSplitAt k α).symm (t, r)) := fun μ g => by
    unfold Ex
    rw [← (Equiv.funSplitAt k α).symm.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun t => tsum_congr fun r => ?_
    rw [piPMF_apply, Fintype.prod_eq_mul_prod_subtype_ne _ k]
    congr 2
    · simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · exact Finset.prod_congr rfl fun j _ => by simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have hu : ∀ (t t' : α) (r : {j // j ≠ k} → α), Function.update ((Equiv.funSplitAt k α).symm (t', r)) k t
      = (Equiv.funSplitAt k α).symm (t, r) := fun t t' r => by
    funext j; by_cases h : j = k
    · subst h; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [key]
  simp only [key μ]
  unfold Ex
  refine tsum_congr fun t => ?_
  simp only [hu, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    Function.update_self]
  congr 1
  refine tsum_congr fun r => ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2]

theorem Ex_pi_self [Fintype κ] [DecidableEq κ] (μ : κ → PMF α) (k : κ) (f : (κ → α) → ℝ≥0∞) :
    Ex (piPMF μ) f = Ex (μ k) fun t => Ex (piPMF μ) fun ts => f (Function.update ts k t) := by
  conv_lhs => rw [← Function.update_eq_self k μ, Ex_pi_update]

theorem Ex_pi_le [Fintype κ] {μ ν : κ → PMF α} {c : κ → ℝ≥0∞} (h : ∀ k a, μ k a ≤ c k * ν k a)
    (f : (κ → α) → ℝ≥0∞) : Ex (piPMF μ) f ≤ (∏ k, c k) * Ex (piPMF ν) f :=
  Ex_le_of_le (fun ts => by
    rw [piPMF_apply, piPMF_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun k _ => h k _) f

theorem le_of_Ex_le {p q : PMF α} {c : ℝ≥0∞} (h : ∀ f, Ex p f ≤ c * Ex q f) (a : α) : p a ≤ c * q a := by
  rw [← Ex_single p, ← Ex_single q]; exact h _

end Rime.Lemmas.Tokens
