import LowerBounds.Copies.Proof.FilteredTurn
import LowerBounds.Copies.Proof.Budget
/-! # Refusing processes, recoded -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak Function
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball

theorem pmf_ext {β : Type} {p p' : PMF β} (h : ∀ g, Common.mean p g = Common.mean p' g) : p = p' := PMF.ext fun b => by
  have := h fun x => if x = b then 1 else 0
  simpa [Common.mean] using this

/-- A draw that is accepted may be drawn again from the accepted values. -/
theorem mean_redraw {α : Type} (ν : PMF α) (ok : Set α) (h : ∃ c ∈ ok, c ∈ ν.support) (G G' : α → ℝ≥0∞) :
    Common.mean ν (fun c => if c ∈ ok then Common.mean (ν.filter ok h) G else G' c) =
      Common.mean ν fun c => if c ∈ ok then G c else G' c := by
  have split : ∀ F : α → ℝ≥0∞, Common.mean ν (fun c => if c ∈ ok then F c else G' c) =
      ∑' c, ok.indicator ν c * F c + Common.mean ν fun c => if c ∈ ok then 0 else G' c := fun F => by
    rw [Common.mean, Common.mean, ← ENNReal.tsum_add]
    exact tsum_congr fun c => by by_cases hc : c ∈ ok <;> simp [hc]
  have p0 : ∑' c, ok.indicator ν c ≠ 0 := by simpa using h
  rw [split fun _ => Common.mean (ν.filter ok h) G, split G, ENNReal.tsum_mul_right, Common.mean, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun c => ?_
  rw [PMF.filter_apply, mul_comm (ok.indicator ν c), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel p0 (ν.tsum_coe_indicator_ne_top ok), one_mul]

variable {Ω K ι St In Out : Type} {ℓ : ℕ} (S : Capped Ω K ι St In Out ℓ) (ok : Set Poly)
  (h : ∃ c ∈ ok, c ∈ S.chal.support)

theorem mean_recode (t : ℕ) (st : St) (m : In) (G : St × Out × Option (Vec ℓ ℤ) → ℝ≥0∞) (hG : ∀ a b, G (a, b, none) = 0) :
    Common.mean ((S.recode ok h).code.act t st m) G = S.chal.toOuterMeasure ok * Common.mean (S.code.act t st m) G := by
  simp only [Capped.recode]
  rw [mean_bind, ← mean_mul]
  congr 1; funext r
  rcases r with ⟨a, b, _ | y⟩
  · simp [hG]
  · simp only
    rw [mean_map, prob_eq, mul_comm, ← mean_mul]
    congr 1; funext c
    by_cases hc : c ∈ ok <;> simp [hc, hG, ind]

theorem mem_recode {t : ℕ} {st : St} {m : In} {r : St × Out × Option (Vec ℓ ℤ)}
    (hr : r ∈ ((S.recode ok h).code.act t st m).support) {y : Vec ℓ ℤ} (hy : y ∈ r.2.2) :
    r ∈ (S.code.act t st m).support := by
  simp only [Capped.recode, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨a, b, _ | y'⟩, h1, h2⟩ := hr
  · rw [PMF.mem_support_pure_iff] at h2; exact h2 ▸ h1
  · simp only [PMF.mem_support_map_iff] at h2
    obtain ⟨c, -, rfl⟩ := h2
    split_ifs at hy ⊢
    · exact h1
    · simp at hy

theorem recoding : Recoding := by
  intro Ω K ι St In Out ℓ S ok h
  refine ⟨fun s => ?_, fun v η B hS => ⟨hS.key, fun t st m r hr y hy => hS.nonce t st m r (mem_recode S ok h hr hy) y hy,
    fun t st m k => ?_⟩, fun w τ v η B hS => ⟨hS.pos, hS.fair, hS.key, hS.weight,
      fun t st m r hr y hy => hS.nonce t st m r (mem_recode S ok h hr hy) y hy, fun t st m k a => ?_⟩⟩
  · simp only [Capped.net, Capped.refusing, Capped.recode, PMF.bind_bind]
    congr 1; funext t st m; congr 1; funext r
    rcases r with ⟨a, b, _ | y⟩
    · simp
    · refine pmf_ext fun g => ?_
      simp only [mean_bind, mean_map]
      have := mean_redraw S.chal ok h (fun c => g (S.code.learn a c, b, some (c, y + scale c s)))
        fun c => g (S.code.learn a c, b, none)
      refine Eq.trans ?_ (this.trans ?_) <;> congr 1 <;> funext c <;> by_cases hc : c ∈ ok <;>
        simp [hc, mean_map]
  · rw [prob_eq, mean_recode S ok h t st m _ (by simp), mean_recode S ok h t st m _ (by simp [ind]), mul_left_comm,
      ← prob_eq]
    exact mul_le_mul_right (hS.square t st m k) _
  · change Common.mean ((S.recode ok h).code.act t st m) _ ≤ _ * ((S.recode ok h).code.act t st m).toOuterMeasure _
    rw [prob_eq, mean_recode S ok h t st m _ (by simp), mean_recode S ok h t st m _ (by simp [ind]), mul_left_comm,
      ← prob_eq]
    exact mul_le_mul_right (hS.square t st m k a) _

theorem exp_17_25 : Real.exp (-(11 - 0.1)) ≤ 1 / 49152 := by
  have h1 : (59000 : ℝ) ≤ Real.exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11)
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  rw [sub_eq_add_neg, Real.exp_add]
  nlinarith [Real.add_one_le_exp (-0.1 : ℝ), Real.exp_pos (-0.1 : ℝ)]

theorem boundAt_17_25 : boundAt (100 / 99) 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000 ≤ 1 / 16 := by
  unfold boundAt bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans exp_17_25) (by norm_num)) (by norm_num)
  norm_num

theorem boundAt_any {κ : ℝ} {Q : ℕ} (hκ : 1 ≤ κ) (hQ : κ * 2 ^ 26 ≤ Q) :
    boundAt κ 6 49 Q ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000 ≤ 1 / 16 := by
  unfold boundAt bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans exp_17_25) (by norm_num)) (by norm_num)
  push_cast
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem refusing_of_bound {Ω K W St In Out : Type} {n Q X : ℕ} {κ : ℝ} {δ : ℝ≥0∞} {S : Capped Ω K (Fin 9) St In Out 6}
    {ok : Set Poly} {h : ∃ c ∈ ok, c ∈ S.chal.support} {π : Worlds (Fin 9) W}
    {A : K → W → List (Option (Seen Out 6)) → In} {quiet : In} (hS : S.Short (6000 ^ 2) 68 48000)
    (hF : Filtered S.chal (S.chal.filter ok h) 49 κ) (hQ : 0 < Q) (hX : Q ≤ 9 * X)
    (hb : boundAt κ 6 49 Q ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000 ≤ 1 / 16)
    (hδ : ∀ i, ((S.recode ok h).lone π A quiet n i).toOuterMeasure {x | x < X} ≤ δ) :
    15 / 16 ≤ (S.recode ok h).win π A n (average 49) Q + 9 * δ := by
  have h1 := sureBudget Ω K (Fin 9) W St In Out 6 Q n _ _ _ _ _ (S.recode ok h) π A quiet (fun _ => X)
    ((recoding _ _ _ _ _ _ _ S ok h).2.1 _ _ _ hS) (filteredIsCeiling 6 49 _ _ _ _ κ _ _ (by norm_num) hQ
      (by norm_num) hF) (by simpa using hX)
  have h2 : ∑ i, ((S.recode ok h).lone π A quiet n i).toOuterMeasure {x | x < X} ≤ 9 * δ := by
    simpa using sum_le_card_nsmul univ _ δ fun i _ => hδ i
  have h3 : ENNReal.ofReal (boundAt κ 6 49 Q ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000) ≤ 1 / 16 := by
    refine (ENNReal.ofReal_le_ofReal hb).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h4 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, show (15 + 1 : ℝ≥0∞) = 16 by norm_num, ENNReal.div_self] <;> simp
  refine (ENNReal.add_le_add_iff_right (a := 1 / 16) (by simp)).1 (h4.le.trans (h1.trans ?_))
  exact add_le_add (add_le_add_right h2 _) h3

theorem refusingAt17Of25 : RefusingAt17Of25 := fun _ _ _ _ _ _ _ _ _ _ h _ _ _ hS hν hok hκ hδ =>
  refusing_of_bound hS (filtered_of_respects h hν hok (by linarith)) (by norm_num) (by norm_num) boundAt_17_25 hδ

theorem refusingAtAnyRate : RefusingAtAnyRate := by
  intro _ _ _ _ _ _ _ Q _ κ _ _ _ h _ _ _ hS hν hok hκ hQ hX hδ
  have hF := filtered_of_respects h hν hok hκ
  have h0 : (0 : ℝ) < Q := by nlinarith [hF.one_le]
  exact refusing_of_bound hS hF (by exact_mod_cast h0) hX (boundAt_any hF.one_le hQ) hδ
end LowerBounds.Copies
