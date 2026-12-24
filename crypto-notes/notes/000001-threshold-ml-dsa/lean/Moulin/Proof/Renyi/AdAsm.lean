import Moulin.Proof.Renyi.AdAsmShell

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type}

namespace Asm

lemma bern {m : ℝ} (hm : 0 ≤ m) : ∀ k : ℕ, (1 - k * m) * (1 + m) ^ k ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := bern hm k
    have h0 : 0 ≤ (1 + m) ^ k := by positivity
    have h1 : (1 - ((k : ℝ) + 1) * m) * (1 + m) ≤ 1 - k * m := by
      have : (0 : ℝ) ≤ (k + 1) * m ^ 2 := by positivity
      nlinarith
    push_cast
    calc (1 - ((k : ℝ) + 1) * m) * (1 + m) ^ (k + 1)
        = (1 - ((k : ℝ) + 1) * m) * (1 + m) * (1 + m) ^ k := by ring
      _ ≤ (1 - k * m) * (1 + m) ^ k := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ 1 := ih

lemma xiSq_mono {n n' H k : ℕ} {β gb gam ψ1 ch la lam2 nk : ℝ} (hn : n ≤ n') (hβ : 0 ≤ β)
    (hgb : 0 ≤ gb) (hgam : 0 ≤ gam) (hla : 0 < la) (hl2 : 1 ≤ lam2) :
    xiSq n H k β gb gam ψ1 ch la lam2 nk ≤ xiSq n' H k β gb gam ψ1 ch la lam2 nk := by
  unfold xiSq
  have h1 : (1 + la) ^ n ≤ (1 + la) ^ n' := pow_le_pow_right₀ (by linarith) hn
  have h2 : lam2 ^ n ≤ lam2 ^ n' := pow_le_pow_right₀ hl2 hn
  have h3 : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have h4 : 0 ≤ lam2 := by linarith
  gcongr

open Classical in
lemma pot_chi {Y : Layout ι J} {A : Acts Y V} (K : Calc A) {ρ Smax gb ω eb μ sW NA W : ℝ}
    (R : Prim ρ Smax gb ω eb A) (C0 : St ι J V → Prop) (hC : ∀ s, C0 s → 1 ≤ W * ell ρ A s)
    (hW0 : 0 ≤ W) (hW : W ≤ sW ^ 2) (hω : 0 < ω) (hsW : 0 < sW) (hNA : 0 < NA) (hμ : 0 < μ)
    (T : Finset ℕ) (H : ℕ → (ι → ℝ) → ℝ) (ξ : ℕ → ℝ) (hξ : ∀ k ∈ T, 0 < ξ k)
    (hH : ∀ k ∈ T, Pot A (fun s => (PP ρ Smax gb A (H k) s - QQ Y (H k) s) ^ 2) (ξ k ^ 2))
    (Ar : (ι → ℝ) → ℝ) (hAr : Tame Ar) (hA : ∫ y, Ar y ^ 2 ∂(γ ι) ≤ NA ^ 2)
    (E Pf Q : St ι J V → ℝ) (hE : ∀ s, 1 ≤ E s ∧ E s ≤ 1 + μ)
    (hP : ∀ s, Pf s = E s + (PP ρ Smax gb A Ar s + ∑ k ∈ T, PP ρ Smax gb A (H k) s))
    (hQ : ∀ s, Q s = 1 + (QQ Y Ar s + ∑ k ∈ T, QQ Y (H k) s)) :
    Pot A (fun s => (if C0 s then Pf s - Q s else 0) ^ 2)
      ((μ + ∑ k ∈ T, ξ k + (ω * sW + 1) * NA) ^ 2) := by
  have p0 : Pot A (fun s => (if C0 s then E s - 1 else 0) ^ 2) (μ ^ 2) :=
    K.pmono _ _ _ _ (fun s => by
      split
      · exact pow_le_pow_left₀ (by linarith [(hE s).1]) (by linarith [(hE s).2]) 2
      · simpa using sq_nonneg μ) le_rfl (K.pconst _ (sq_nonneg μ))
  have p1 := K.sq_sum hμ p0 T (fun k s => if C0 s then PP ρ Smax gb A (H k) s - QQ Y (H k) s else 0)
    ξ hξ fun k hk => K.pmono _ _ _ _ (fun s => by
      split
      · exact le_rfl
      · simpa using sq_nonneg _) le_rfl (hH k hk)
  have hA' : ∫ y, Ar y ^ (2 * 1) ∂(γ ι) ≤ NA ^ (2 * 1) := hA
  have p2 : Pot A (fun s => (if C0 s then PP ρ Smax gb A Ar s else 0) ^ 2) ((ω * sW * NA) ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.psmul _ _ W hW0 (R.pa Ar 1 NA hAr le_rfl hA'))
    · obtain ⟨j1, -, j3, -⟩ := R.jen Ar 1 hAr le_rfl s
      have hl := R.ell_pos s
      split
      · have := hC s ‹_›
        have j3' : PP ρ Smax gb A Ar s ^ 2 ≤ NP ρ Smax gb A 1 Ar s := j3
        nlinarith
      · have : 0 ≤ W * (ell ρ A s * NP ρ Smax gb A 1 Ar s) := by positivity
        simpa using this
    · have : 0 ≤ ω ^ 2 * NA ^ 2 := by positivity
      have e : (ω * sW * NA) ^ 2 = sW ^ 2 * (ω ^ (2 * 1) * NA ^ (2 * 1)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hW this
  have p3 : Pot A (fun s => (if C0 s then -QQ Y Ar s else 0) ^ 2) (NA ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) le_rfl (R.pc Ar 1 NA hAr le_rfl hA')
    obtain ⟨-, j2, -, j4⟩ := R.jen Ar 1 hAr le_rfl s
    split
    · rw [neg_sq]; exact j4
    · simpa using j2
  have hs : 0 ≤ ∑ k ∈ T, ξ k := sum_nonneg fun k hk => (hξ k hk).le
  have p4 := K.sq_add (by positivity) hNA (K.sq_add (by linarith) (by positivity) p1 p2) p3
  refine K.pmono _ _ _ _ (fun s => le_of_eq ?_) (le_of_eq (by ring)) p4
  congr 1
  by_cases h : C0 s
  · simp only [h, if_true, hP, hQ, sum_sub_distrib]; ring
  · simp [h]

end Asm

end Moulin.Proof.Renyi.Ad
