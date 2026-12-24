import LowerBounds.Certificates.Proof.Batch
/-! # A short signed string: the bounds -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function
open scoped ENNReal NNReal

theorem resampled : Resampled := by
  intro ι Ω Str St V F _ _ _ _ P w f R t m ε γ A hR hA hA' sound complete
  set C : Finset (Option ι) := A.map Embedding.some
  have hC : ∀ i, some i ∈ C ↔ i ∈ A := fun i => by simp [C]
  have e1 : C.eraseNone = A := by ext i; rw [mem_eraseNone, hC]
  have e2 : Cᶜ.eraseNone = Aᶜ := by ext i; rw [mem_eraseNone, mem_compl, mem_compl, hC]
  refine (complete C (by simp [C]) (by rwa [card_map])).trans ?_
  refine two_worlds _ (E₁ := fun ρ => ∃ j ∉ C, ρ.verdict = some j) (E₂ := fun ρ => ∃ j ∉ Cᶜ, ρ.verdict = some j)
    (fun ρ hρ => ?_) (sound C (by rwa [e1])) ?_
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hρ.2
    by_cases c : j ∈ C
    · exact .inr ⟨j, by simpa using c, hj⟩
    · exact .inl ⟨j, c, hj⟩
  · rw [hR.verdict_compl C fun v => ∃ j ∉ Cᶜ, v = some j]
    exact sound Cᶜ (by rwa [e2])

variable {ι Ω Str St V F : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V]

/-- The opened value is right exactly when the sum of the shares of `A` agrees in the two batches. -/
theorem wrong_add (P : Scheme ι Ω Str St V) (w : ι → F) (R : Str → PMF (Option Ω)) (A : Finset ι) :
    chance (P.swapWith (A.map Embedding.some) R) (P.Wrong w) + (P.pair R fun r ω =>
      ind (∑ i ∈ A, w i • P.share (P.state ω (some i)) = ∑ i ∈ A, w i • P.share (P.state r (some i)))).toReal = 1 := by
  set C : Finset (Option ι) := A.map Embedding.some
  have hC : ∀ i, some i ∈ C ↔ i ∈ A := fun i => by simp [C]
  have right : mean (P.swapWith C R) (fun ρ => ind (¬ P.Wrong w ρ)) = P.pair R fun r ω =>
      ind (∑ i ∈ A, w i • P.share (P.state ω (some i)) = ∑ i ∈ A, w i • P.share (P.state r (some i))) := by
    rw [P.mean_swap]
    refine congrArg _ (funext fun r => funext fun ω => ?_)
    simp only [Scheme.Wrong, mean_const]
    refine ind_congr ?_
    simp only [not_not, hC]
    rw [← sum_add_sum_compl A, ← sum_add_sum_compl A (fun i => w i • P.share (P.state r (some i))),
      sum_congr rfl fun i (hi : i ∈ A) => by rw [if_pos hi],
      sum_congr rfl fun i (hi : i ∈ Aᶜ) => by rw [if_neg (mem_compl.1 hi)], add_left_inj]
  have b2 := congrArg ENNReal.toReal (mean_ind_add_not (P.swapWith C R) (P.Wrong w))
  rwa [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one, right, ← chance_eq] at b2

theorem halves {f : ℕ} (two : 2 ≤ Fintype.card ι) (half : Fintype.card ι ≤ 2 * f) :
    ∃ A : Finset ι, A.Nonempty ∧ A ≠ univ ∧ #A ≤ f ∧ #Aᶜ ≤ f := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := Fintype.card ι / 2)
    (by rw [card_univ]; omega)
  exact ⟨A, card_pos.1 (by omega), fun e => by rw [e, card_univ] at hA; omega, by omega, by rw [card_compl]; omega⟩

theorem core [Fintype Str] {P : Scheme ι Ω Str St V} {w : ι → F} {f n : ℕ} {δ : ℝ≥0} {ε γ : ℝ}
    (h : Premises P w f n δ ε γ) :
    γ * (1 - (P.fails fun b => P.search b n).toReal - Fintype.card Str * δ) ≤ 2 * ε := by
  obtain ⟨A, hne, hAu, h1, h2⟩ := halves h.two h.half
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.rate)
    (resampled _ _ _ _ _ _ P w f _ _ _ ε γ A (P.search_faithful n) h1 h2 h.sound h.complete)
  have b1 := toReal_le_add (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) Scheme.fails_ne_top
    ((P.search_faithful n).pair_agree _ (h.spread A hne hAu))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at b1
  linarith [wrong_add P w (fun b => P.search b n) A]

theorem shortString : ShortString := by
  intro ι Ω Str St V F _ _ _ _ _ P w f n δ ε γ h hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.rate) (core h)
  linarith [P.fails_search hn]

theorem bits {l : ℕ} {P : Scheme ι Ω (Fin l → Bool) St V} {w : ι → F} {f : ℕ} {δ : ℝ≥0} {ε γ : ℝ}
    (h : Premises P w f (2 ^ (l + 1)) δ ε γ) : γ * (0.8 - 2 ^ l * δ) ≤ 2 * ε := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.rate) (shortString _ _ _ _ _ _ P w f _ δ ε γ h Nat.one_le_two_pow)
  have e : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have : (2 : ℝ) ^ l / (Real.exp 1 * 2 ^ (l + 1)) ≤ 0.2 := by
    rw [div_le_iff₀ (by positivity), pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) l]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  linarith

theorem shortStringBits : ShortStringBits := by
  intro ι Ω St V F _ _ _ _ l P w f δ ε γ h hγ
  have := bits h
  have p : (0 : ℝ) ≤ 2 ^ l * δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hγ p]

theorem stringLength : StringLength := by
  intro ι Ω St V F _ _ _ _ l lam P w f δ γ h hγ hδ
  by_contra hl
  have b := bits h
  have h16 : (16 : ℝ) * 2 ^ l ≤ 2 ^ lam := by
    rw [show (16 : ℝ) * 2 ^ l = 2 ^ (l + 4) by ring]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p : (0 : ℝ) < 2 ^ lam := by positivity
  have t1 : (2 : ℝ) ^ l * δ ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left hδ (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ p]; linarith
  have t2 : (2 : ℝ) ^ (l + 1) / 2 ^ lam ≤ 1 / 8 := by
    rw [div_le_iff₀ p, pow_succ]; linarith
  nlinarith

theorem emptyString : EmptyString := by
  intro ι Ω St V F _ _ _ _ P w f δ ε γ h
  have := core h
  have z : P.miss () = 0 := (mean_ind_eq_zero _ _).2 fun a _ => by simp
  rw [(P.search_faithful 1).fails] at this
  simpa [z, mean_const] using this

end LowerBounds.Certificates
