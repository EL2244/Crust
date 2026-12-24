import LowerBounds.Joint.Proof.Helpers

/-! # Helpers, for variances

On a cell the two shares lift to integers that add up to the value, and they are independent, so their variances add. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
open Real (logb log exp log_pos logb_prod logb_mul exp_pos pi_pos)

section Abstract
variable {Ω T₁ T₂ G : Type} [Fintype Ω] {g₁ : Ω → T₁} {g₂ : Ω → T₂} {tag : Ω → G} {n : ℕ} {Y : Ω → Fin n → ℤ} {w : Ω → ℝ}

theorem exists_lifts {q W : ℤ} (y₁ : T₁ → Fin n → ℤ) (y₂ : T₂ → Fin n → ℤ)
    (hY : ∀ ω k, Y ω k ≡ y₁ (g₁ ω) k + y₂ (g₂ ω) k [ZMOD q]) (hW : ∀ k, Width W fun ω => (Y ω k : ℝ)) (hq : 2 * W < q)
    (mix : ∀ ω ω', tag ω = tag ω' → ∃ ν, tag ν = tag ω ∧ y₁ (g₁ ν) = y₁ (g₁ ω) ∧ y₂ (g₂ ν) = y₂ (g₂ ω')) :
    ∃ f₁ f₂ : G → Fin n → ℤ → ℤ, ∀ ω k, Y ω k = f₁ (tag ω) k (y₁ (g₁ ω) k) + f₂ (tag ω) k (y₂ (g₂ ω) k) := by
  classical
  choose a ha using hW
  have hI : ∀ k ω, ⌈a k⌉ ≤ Y ω k ∧ Y ω k ≤ ⌈a k⌉ + W := fun k ω => ⟨Int.ceil_le.2 (ha k ω).1, by
    have := (ha k ω).2; have := Int.le_ceil (a k)
    have : (Y ω k : ℝ) ≤ (⌈a k⌉ + W : ℤ) := by push_cast; linarith
    exact_mod_cast this⟩
  let F : Fin n → ℤ → ℤ := fun k x => ⌈a k⌉ + (x - ⌈a k⌉) % q
  have eF : ∀ k ω, F k (y₁ (g₁ ω) k + y₂ (g₂ ω) k) = Y ω k := fun k ω => by
    have i := hI k ω
    have : (y₁ (g₁ ω) k + y₂ (g₂ ω) k - ⌈a k⌉) % q = Y ω k - ⌈a k⌉ :=
      ((hY ω k).symm.sub_right _).eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
    simp only [F, this]; ring
  have : ∀ t, ∃ f₁ f₂ : Fin n → ℤ → ℤ, ∀ ω, tag ω = t → ∀ k, Y ω k = f₁ k (y₁ (g₁ ω) k) + f₂ k (y₂ (g₂ ω) k) := fun t => by
    by_cases e : ∃ b, tag b = t
    swap
    · exact ⟨0, 0, fun ω c => absurd ⟨ω, c⟩ e⟩
    obtain ⟨b, rfl⟩ := e
    refine ⟨fun k x => F k (x + y₂ (g₂ b) k), fun k x => F k (y₁ (g₁ b) k + x) - Y b k, fun ω c k => ?_⟩
    obtain ⟨ν, -, e1, e2⟩ := mix ω b c
    obtain ⟨ν', -, e1', e2'⟩ := mix b ω c.symm
    have a1 := eF k ν; have a2 := eF k ν'
    rw [e1, e2] at a1; rw [e1', e2'] at a2
    have d := ((hY ω k).add (hY b k)).sub ((hY ν k).add (hY ν' k))
    rw [e1, e2, e1', e2', show ∀ x y z u : ℤ, x + y + (z + u) - (x + u + (z + y)) = 0 from fun _ _ _ _ => by ring] at d
    have i1 := hI k ω; have i2 := hI k b; have i3 := hI k ν; have i4 := hI k ν'
    have := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.1 d) (by rw [abs_lt]; constructor <;> omega)
    beta_reduce; omega
  choose f₁ f₂ h using this
  exact ⟨f₁, f₂, fun ω k => h _ ω rfl k⟩

/-- On each cell, two independent summands have variances that add up to at most the mean square about any centre. -/
theorem vars_add (hw : ∀ ω, 0 ≤ w ω) (u₁ u₂ : Ω → ℝ) (mx : Ω → Ω → Ω) (inv : ∀ ω ω', mx (mx ω ω') (mx ω' ω) = ω)
    (wt : ∀ ω ω', tag ω = tag ω' → w (mx ω ω') * w (mx ω' ω) = w ω * w ω')
    (h : ∀ ω ω', tag ω = tag ω' → tag (mx ω ω') = tag ω ∧ u₁ (mx ω ω') = u₁ ω ∧ u₂ (mx ω ω') = u₂ ω') (c : ℝ) :
    ∃ μ₁ μ₂ : G → ℝ, ∑ ω, w ω * (u₂ ω - μ₂ (tag ω)) ^ 2 + ∑ ω, w ω * (u₁ ω - μ₁ (tag ω)) ^ 2 ≤
      ∑ ω, w ω * (u₁ ω + u₂ ω - c) ^ 2 := by
  classical
  let A : G → Finset Ω := fun t => univ.filter fun ω => tag ω = t
  let μ : (Ω → ℝ) → G → ℝ := fun u t => (∑ ω ∈ A t, w ω * u ω) / ∑ ω ∈ A t, w ω
  refine ⟨μ u₁, μ u₂, ?_⟩
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to (t := univ.image tag) (g := tag) (by simp),
    ← sum_fiberwise_of_maps_to (t := univ.image tag) (g := tag) (f := fun ω => w ω * (u₁ ω + u₂ ω - c) ^ 2) (by simp)]
  refine sum_le_sum fun t _ => ?_
  rw [sum_congr rfl (g := fun ω => w ω * (u₂ ω - μ u₂ t) ^ 2 + w ω * (u₁ ω - μ u₁ t) ^ 2) fun ω hω => by
    rw [(mem_filter.1 hω).2]]
  rcases (sum_nonneg fun ω (_ : ω ∈ A t) => hw ω).eq_or_lt with z | z
  · have := (sum_eq_zero_iff_of_nonneg fun ω _ => hw ω).1 z.symm
    exact sum_le_sum fun ω hω => by simp [this ω hω]
  have m0 : ∀ u, ∑ ω ∈ A t, w ω * (u ω - μ u t) = 0 := fun u => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, μ]; rw [mul_div_cancel₀ _ z.ne', sub_self]
  have cov : ∑ ω ∈ A t, w ω * ((u₁ ω - μ u₁ t) * (u₂ ω - μ u₂ t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : _ * ∑ ω ∈ A t, w ω = 0)).resolve_right z.ne'
    rw [← zero_mul (∑ ω ∈ A t, w ω * (u₂ ω - μ u₂ t)), ← m0 u₁, sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
    have mem : ∀ p ∈ A t ×ˢ A t, tag p.1 = tag p.2 ∧ (mx p.1 p.2, mx p.2 p.1) ∈ A t ×ˢ A t := fun p hp => by
      simp only [A, mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.trans hp.2.symm, (h _ _ (hp.1.trans hp.2.symm)).1.trans hp.1, (h _ _ (hp.2.trans hp.1.symm)).1.trans hp.2⟩
    symm
    refine sum_bij' (fun p _ => (mx p.1 p.2, mx p.2 p.1)) (fun p _ => (mx p.1 p.2, mx p.2 p.1)) (fun p hp => (mem p hp).2)
      (fun p hp => (mem p hp).2) (fun p _ => Prod.ext (inv ..) (inv ..)) (fun p _ => Prod.ext (inv ..) (inv ..))
      fun p hp => ?_
    obtain ⟨-, e1, e2⟩ := h _ _ (mem p hp).1
    simp only [e1, e2]
    linear_combination -((u₁ p.1 - μ u₁ t) * (u₂ p.2 - μ u₂ t)) * wt _ _ (mem p hp).1
  have e : ∑ ω ∈ A t, w ω * (u₁ ω + u₂ ω - c) ^ 2 = ∑ ω ∈ A t, (w ω * (u₂ ω - μ u₂ t) ^ 2 + w ω * (u₁ ω - μ u₁ t) ^ 2) +
      2 * ∑ ω ∈ A t, w ω * ((u₁ ω - μ u₁ t) * (u₂ ω - μ u₂ t)) + 2 * (μ u₁ t + μ u₂ t - c) *
      (∑ ω ∈ A t, w ω * (u₁ ω - μ u₁ t) + ∑ ω ∈ A t, w ω * (u₂ ω - μ u₂ t)) + (μ u₁ t + μ u₂ t - c) ^ 2 * ∑ ω ∈ A t, w ω := by
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, cov, m0, m0]
  nlinarith [mul_nonneg (sq_nonneg (μ u₁ t + μ u₂ t - c)) z.le]

theorem gauss_side {T : Type} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hn : 0 < n) (g : Ω → T) (μ : G → T → Fin n → ℝ)
    (N : T → ℝ) (N0 : ∀ t, 0 < N t) (hN : ∀ t, ∃ S : Finset G, (∀ ω, g ω = t → tag ω ∈ S) ∧ (S.card : ℝ) ≤ N t) :
    (2 : ℝ) ^ (2 * (condEnt w g Y - ∑ ω, w ω * logb 2 (N (g ω))) / n) / (2 * Real.pi * exp 1) ≤
      (∑ k, ∑ ω, w ω * (Y ω k - μ (tag ω) (g ω) k) ^ 2) / n + 1 / 12 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ k, ∑ ω, w ω * (Y ω k - μ (tag ω) (g ω) k) ^ 2 := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ sum_nonneg fun k _ => sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)
  obtain ⟨v, hv⟩ : ∃ v, v = E / n + 1 / 12 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have p := pi_pos
  have b := condEnt_le_advice hw g Y tag N N0 hN (fun x t y => ∏ k, gaussGuess v (μ t x k) (y k))
    (fun x t y => prod_nonneg fun k _ => (gaussGuess_pos v0 _ _).le)
    (fun x t => prod_guess _ (fun k _ => (gaussGuess_pos v0 _ _).le) fun k => gaussGuess_sum v0 _)
    fun ω => prod_pos fun k _ => gaussGuess_pos v0 _ _
  have e : ∀ ω, w ω * (logb 2 (N (g ω)) - logb 2 (∏ k, gaussGuess v (μ (tag ω) (g ω) k) (Y ω k))) =
      w ω * logb 2 (N (g ω)) + (w ω * (n * (logb 2 (2 * Real.pi * v) / 2) + n / 12 / (2 * v * log 2)) +
      (∑ k, w ω * (Y ω k - μ (tag ω) (g ω) k) ^ 2) / (2 * v * log 2)) := fun ω => by
    rw [sub_eq_add_neg, logb_prod _ _ fun k _ => (gaussGuess_pos v0 _ _).ne', ← sum_neg_distrib,
      sum_congr rfl fun k _ => neg_logb_gaussGuess v0 _ _, sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [sum_congr rfl fun ω _ => e ω, sum_add_distrib, sum_add_distrib, ← sum_mul, h1, ← sum_div, sum_comm, ← hE,
    show E = n * (v - 1 / 12) by rw [hv]; field_simp; ring] at b
  rw [← hE, ← hv, div_le_iff₀ (by positivity)]
  refine two_rpow_le (by positivity) ?_
  rw [show v * (2 * Real.pi * exp 1) = 2 * Real.pi * v * exp 1 by ring, logb_mul (by positivity) (exp_pos 1).ne',
    show logb 2 (exp 1) = 1 / log 2 by simp [logb], div_le_iff₀ n0]
  have : n / 12 / (2 * v * log 2) + n * (v - 1 / 12) / (2 * v * log 2) = n / 2 * (1 / log 2) := by field_simp; ring
  linarith
end Abstract

theorem claimHelpersVar : ClaimHelpersVar := by
  intro ι _ _ X _ K _ M A B _ _ π S₁ S₂ n q W Y hn hp ⟨⟨y₁, y₂, hy⟩, hW⟩ hq
  classical
  let mx : (K × ∀ i, X i) → (K × ∀ i, X i) → K × ∀ i, X i := fun z z' => (z.1, (S₂ \ S₁).piecewise z'.2 z.2)
  have hm := fun z z' => Protocol.helper_mix (π := π) (S₁ := S₁) (S₂ := S₂) hp z z'
  obtain ⟨f₁, f₂, hf⟩ := exists_lifts (tag := π.cutTag S₁ S₂) y₁ y₂ hy hW hq fun z z' e =>
    ⟨mx z z', (hm z z' e).1, congrArg _ (hm z z' e).2.1, congrArg _ (hm z z' e).2.2⟩
  choose μ₁ μ₂ hμ using fun k => vars_add (tag := π.cutTag S₁ S₂) (Protocol.wt_nonneg (π := π))
    (fun z => f₁ (π.cutTag S₁ S₂ z) k (y₁ (π.view S₁ z) k)) (fun z => f₂ (π.cutTag S₁ S₂ z) k (y₂ (π.view S₂ z) k)) mx
    (fun z z' => Prod.ext rfl (funext fun i => by by_cases c : i ∈ S₂ \ S₁ <;> simp [mx, Finset.piecewise, c]))
    (fun z z' e => by
      have : z.1 = z'.1 := congrArg (·.2.1) e
      simp only [Protocol.wt, mx, this, Inputs.wt]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (π.key _) (∏ i, _), ← prod_mul_distrib, ← prod_mul_distrib]
      exact congrArg _ (prod_congr rfl fun i _ => by by_cases c : i ∈ S₂ \ S₁ <;> simp [Finset.piecewise, c, mul_comm]))
    (fun z z' e => by
      obtain ⟨e0, e1, e2⟩ := hm z z' e
      exact ⟨e0, by simp only [mx, e0, e1], by simp only [mx, e0, e2, e]⟩) (π.mean fun z => Y z k)
  have M0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have a := gauss_side (Y := Y) (tag := π.cutTag S₁ S₂) (Protocol.wt_nonneg (π := π)) Protocol.wt_sum hn (π.view S₁)
    (fun t x k => f₁ t k (y₁ x k) + μ₂ k t)
    (fun t => (Fintype.card M : ℝ) ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps t.1)) (fun _ => pow_pos M0 _) fun t => by
      by_cases e : ∃ z₀, π.view S₁ z₀ = t
      · obtain ⟨z₀, rfl⟩ := e
        obtain ⟨S, h1, h2⟩ := Protocol.helper_advice (π := π) (S₁ := S₁) (S₂ := S₂) z₀
        exact ⟨S, h1, by exact_mod_cast h2⟩
      · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp only [card_empty, Nat.cast_zero]; positivity⟩
  have b := gauss_side (Y := Y) (tag := π.cutTag S₁ S₂) (Protocol.wt_nonneg (π := π)) Protocol.wt_sum hn (π.view S₂)
    (fun t x k => f₂ t k (y₂ x k) + μ₁ k t) (fun _ => 1) (fun _ => one_pos) fun t => by
      by_cases e : ∃ z₀, π.view S₂ z₀ = t
      · obtain ⟨z₀, rfl⟩ := e
        exact ⟨{π.cutTag S₁ S₂ z₀}, fun z e => mem_singleton.2 (Protocol.helper_known _ _ e), by simp⟩
      · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp⟩
  have e : ∑ z, π.wt z * logb 2 ((Fintype.card M : ℝ) ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps (π.view S₁ z).1)) =
      (∑ κ, π.key κ * sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps κ)) * logb 2 (Fintype.card M) := by
    simp only [Real.logb_pow, Protocol.view, Protocol.wt, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun κ _ => ?_
    rw [← sum_mul, ← mul_sum, π.coins.wt_sum]; ring
  simp only [Real.logb_one, mul_zero, sum_const_zero, sub_zero] at b
  rw [e] at a
  rw [add_div]
  refine (add_le_add b a).trans ?_
  rw [add_add_add_comm, ← add_div, ← sum_add_distrib]
  refine add_le_add (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg n)) (by norm_num)
  refine le_trans (le_of_eq ?_) ((add_comm _ _).trans_le (hμ k) |>.trans (le_of_eq ?_))
  · congr 1 <;> exact sum_congr rfl fun z _ => by rw [hf z k]; push_cast; ring
  · exact sum_congr rfl fun z _ => by rw [← Int.cast_add, ← hf z k]

end LowerBounds.Joint
