import MoulinMajority.Live.Hints.Proof.Cosets
import MoulinMajority.Live.Hints.Proof.CosetsMixed
/-! # The four kinds of terms in the count, on normal vectors -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games
open scoped ENNReal

theorem ideal_mono (κ : Reals) {F F' : Pair → ℝ≥0∞} (h : ∀ z, F z ≤ F' z) : ideal κ F ≤ ideal κ F' :=
  ENNReal.tsum_le_tsum fun z => mul_le_mul_right (h z) _
theorem ideal_add (κ : Reals) (F F' : Pair → ℝ≥0∞) : ideal κ (fun z => F z + F' z) = ideal κ F + ideal κ F' := by
  simp only [ideal, mul_add, ENNReal.tsum_add]
theorem ideal_mul (κ : Reals) (c : ℝ≥0∞) (F : Pair → ℝ≥0∞) : ideal κ (fun z => c * F z) = c * ideal κ F := by
  simp only [ideal, ← ENNReal.tsum_mul_left]; exact tsum_congr fun z => mul_left_comm ..
theorem ideal_sum {ι : Type} (s : Finset ι) (κ : Reals) (F : ι → Pair → ℝ≥0∞) :
    ideal κ (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, ideal κ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [ideal]
  | insert a s h ih => simp only [sum_insert h, ideal_add, ih]
theorem under_mul (a) (c : ℝ≥0∞) (Φ) : under a (fun r => c * Φ r) = c * under a Φ := by
  simp only [under, mul_sum]; exact sum_congr rfl fun r _ => mul_left_comm ..

theorem shuffle (a b c d e : ℝ≥0∞) : a * b * (c * (d * e)) = a * d * (b * e) * c := by ring
theorem shuffle' (a b c : ℝ≥0∞) : a * b * c = a * (c * b) := by ring

/-- The places of the vector w, before an offset. -/
def base (W w : Vec 6 Fq) (i : Fin (6 * 256)) : ZMod 1024 := res (enc' 14 (w + W) i)
variable {A : Mat} (ev : Smoothing.Even (1 / 2 ^ 40) 69000 165 A) (sm : Smooth) {W : Vec 6 Fq} {a : Fin (6 * 256) → ZMod 1024}
  (sp : ∀ Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞, mean (unif (Vec 6 Fq)) (fun w => Φ (base W w)) = under a Φ) (κ : Reals)
include ev sm sp
theorem uniform_ge (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) :
    .ofReal (1 - 1 / 2 ^ 40) * under a Φ ≤ ideal κ fun z => Φ (base W (Common.image A z)) := by
  rw [← sp]
  exact cosetGe _ _ _ A (by norm_num) (by norm_num) ev sm.2.1 (le_trans (by norm_num) sm.2.2.2.1) κ fun w => Φ (base W w)
/-- Weights on the coefficients of z that lie under mixtures. -/
theorem weighted_le (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) (f₁ : Fin (5 * 256) → ℤ → ℝ≥0∞) (M₁ : Fin (5 * 256) → ℝ≥0∞)
    (f₂ : (Fin (6 * 256) → ZMod 1024) → Fin (6 * 256) → ℤ → ℝ≥0∞) (M₂ : (Fin (6 * 256) → ZMod 1024) → Fin (6 * 256) → ℝ≥0∞)
    (h₁ : ∀ j, Mixed 69000 (fun z => bell s₁ (z - κ.1 j) * f₁ j z) (M₁ j))
    (h₂ : ∀ r i, Mixed 165 (fun z => bell s₂ (z - κ.2 i) * f₂ r i z) (M₂ r i)) :
    ideal κ (fun z => Φ (base W (Common.image A z)) * ((∏ j, f₁ j (z.1 j)) * ∏ i, f₂ (base W (Common.image A z)) i (z.2 i))) ≤
      .ofReal (1 + 1 / 2 ^ 40) * under a fun r => (∏ j, M₁ j) * (Φ r * ∏ i, M₂ r i) := by
  have := cosetLe _ _ _ A (by norm_num) (by norm_num) ev (fun w => Φ (base W w)) (fun _ j z => bell s₁ (z - κ.1 j) * f₁ j z)
    (fun w i z => bell s₂ (z - κ.2 i) * f₂ (base W w) i z) (fun _ => M₁) (fun w => M₂ (base W w)) (fun _ => h₁) fun w => h₂ _
  rw [← sp]
  refine le_trans (le_of_eq (tsum_congr fun z => ?_)) (this.trans_eq (congrArg _ (mean_congr _ fun w _ => ?_)))
  · rw [prod_mul_distrib, prod_mul_distrib]
    exact shuffle _ _ _ _ _
  · exact shuffle' _ _ _
omit ev sp in
theorem one₁ (j) : Mixed 69000 (fun z => bell s₁ (z - κ.1 j) * 1) 1 := by simpa using Mixed.bell (κ.1 j) sm.2.1
omit ev sp in
theorem one₂ (i) : Mixed 165 (fun z => bell s₂ (z - κ.2 i) * 1) 1 := by
  simpa using Mixed.bell (σ := 165) (κ.2 i) (le_trans (by norm_num) sm.2.2.2.1)
theorem uniform_le (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) :
    ideal κ (fun z => Φ (base W (Common.image A z))) ≤ .ofReal (1 + 1 / 2 ^ 40) * under a Φ := by
  simpa using weighted_le ev sm sp κ Φ (fun _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) (fun _ _ => 1) (one₁ sm κ) fun _ => one₂ sm κ
theorem long_part (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) (j) {T : ℝ} (hT : 0 ≤ T) :
    ideal κ (fun z => Φ (base W (Common.image A z)) * ind (T ≤ |z.1 j - κ.1 j|)) ≤
      .ofReal (1 + 1 / 2 ^ 40) * (.ofReal (2 * Real.exp (-T ^ 2 / (2 * s₁ ^ 2))) * under a Φ) := by
  have := weighted_le ev sm sp κ Φ (fun j' z => if j' = j then ind (T ≤ |z - κ.1 j|) else 1)
    (fun j' => if j' = j then .ofReal (2 * Real.exp (-T ^ 2 / (2 * s₁ ^ 2))) else 1) (fun _ _ _ => 1) (fun _ _ => 1)
    (fun j' => by
      split_ifs with h
      · subst h; exact Mixed.far _ sm.2.1 (lt_of_lt_of_le (by norm_num) sm.2.1) hT
      · exact one₁ sm κ j') fun _ => one₂ sm κ
  simpa only [prod_ite_eq', mem_univ, if_true, prod_const_one, mul_one, under_mul, prod_dite_eq', ite_apply,
    show ∀ z : Pair, ∏ j', (if j' = j then ind (T ≤ |(z.1 j' : ℝ) - κ.1 j|) else 1) = ind (T ≤ |z.1 j - κ.1 j|) from fun z => by
      rw [prod_eq_single j (fun b _ h => if_neg h) (by simp), if_pos rfl]] using this
theorem wide_part (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) (i) {T : ℝ} (hT : 0 ≤ T) :
    ideal κ (fun z => Φ (base W (Common.image A z)) * ind (T ≤ |z.2 i - κ.2 i|)) ≤
      .ofReal (1 + 1 / 2 ^ 40) * (.ofReal (2 * Real.exp (-T ^ 2 / (2 * s₂ ^ 2))) * under a Φ) := by
  have s165 : (165 : ℝ) ≤ s₂ := le_trans (by norm_num) sm.2.2.2.1
  have := weighted_le ev sm sp κ Φ (fun _ _ => 1) (fun _ => 1) (fun _ i' z => if i' = i then ind (T ≤ |z - κ.2 i|) else 1)
    (fun _ i' => if i' = i then .ofReal (2 * Real.exp (-T ^ 2 / (2 * s₂ ^ 2))) else 1) (one₁ sm κ)
    fun _ i' => by
      split_ifs with h
      · subst h; exact Mixed.far _ s165 (lt_of_lt_of_le (by norm_num) s165) hT
      · exact one₂ sm κ i'
  have e (z : Pair) : ∏ i', (if i' = i then ind (T ≤ |(z.2 i' : ℝ) - κ.2 i|) else 1) = ind (T ≤ |z.2 i - κ.2 i|) := by
    rw [prod_eq_single i (fun b _ h => if_neg h) (by simp), if_pos rfl]
  simp only [e, prod_ite_eq', mem_univ, if_true, prod_const_one, one_mul] at this
  refine this.trans_eq (congrArg _ ?_)
  rw [← under_mul]; exact congrArg _ (funext fun r => mul_comm ..)
omit ev sm sp in
theorem many_le {ι : Type} [Fintype ι] (P : ι → Prop) {η : ℝ} (hη : 0 ≤ η) :
    ind (56 ≤ #{i | P i}) ≤ .ofReal (1 / (1 + η) ^ 56) * ∏ i, (1 + .ofReal η * ind (P i)) := by
  by_cases h : 56 ≤ #{i | P i}
  swap; · rw [ind_neg h]; exact zero_le
  have e : ∏ i, (1 + ENNReal.ofReal η * ind (P i)) = .ofReal ((1 + η) ^ #{i | P i}) := by
    rw [ENNReal.ofReal_pow (by linarith), ← prod_const, prod_filter, ENNReal.ofReal_add zero_le_one hη, ENNReal.ofReal_one]
    exact prod_congr rfl fun i _ => by by_cases p : P i <;> simp [ind, p]
  rw [ind_pos h, e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) h
theorem hints_le {Φ : ZMod 1024 → ℝ → ℝ} (h0 : ∀ r x, 0 ≤ Φ r x)
    (mx : ∀ r L κ, Mixed 165 (fun z => bell s₂ (z - κ) * ind (Crosses r L (z - κ))) (.ofReal (Φ r L)))
    (B : (Fin (6 * 256) → ZMod 1024) → Prop) (b) (L : Fin (6 * 256) → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ideal κ (fun z => ind (B (base W (Common.image A z) + b) ∧ 56 ≤ #{i | Crosses ((base W (Common.image A z) + b) i) (L i) (z.2 i - κ.2 i)})) ≤
      .ofReal (1 / (1 + η) ^ 56) * (.ofReal (1 + 1 / 2 ^ 40) *
        under a fun r => ind (B (r + b)) * ∏ i, .ofReal (1 + η * Φ ((r + b) i) (L i))) := by
  have := weighted_le ev sm sp κ (fun r => ind (B (r + b))) (fun _ _ => 1) (fun _ => 1)
    (fun r i z => 1 + .ofReal η * ind (Crosses ((r + b) i) (L i) (z - κ.2 i))) (fun r i => .ofReal (1 + η * Φ ((r + b) i) (L i)))
    (one₁ sm κ) fun r i => by
      refine ((one₂ sm κ i).add ((mx ((r + b) i) (L i) (κ.2 i)).smul (.ofReal η))).mono (fun z => le_of_eq (by ring)) (le_of_eq ?_)
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hη (h0 _ _)), ENNReal.ofReal_one, ENNReal.ofReal_mul hη]
  simp only [prod_const_one, one_mul] at this
  refine le_trans (ideal_mono κ fun z => ?_) ((ideal_mul κ _ _).trans_le (mul_le_mul_right this _))
  rw [ind_and, mul_left_comm]
  exact mul_le_mul_right (many_le _ hη) _
end MoulinMajority.Live.Hints
