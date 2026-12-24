-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgCount`.
import Moulin.Proof.Majority.Alg.Field
import MoulinHelped.Proof.Check.Fit
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgBlind
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {t : Task G} {x : Bool → Party G → Vals}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem four_le (b : Bool) : 8 ≤ (count t b).1 ∧ (count t b).1 ≤ place t b 11 := by
  refine ⟨by cases b <;> simp only [count, if_true, Bool.false_eq_true, if_false] <;> omega, ?_⟩
  rw [← place_3]
  exact place_mono t b (by norm_num)
theorem ordered_fst {b : Bool} {u : Vals} {n : ℕ} (hn : n < place t b 11) (h : (u n).1 ≠ 0) :
    (∃ k < (weighs t b).1, (ordered t b u k).1 ≠ 0) ∨ ∃ c < 8, (ordered t b u ((weighs t b).1 + c)).1 ≠ 0 := by
  obtain ⟨h4, hp⟩ := four_le (t := t) b
  simp only [weighs, ordered, cat, skip]
  by_cases a : n < (count t b).1 - 8
  · exact .inl ⟨n, by omega, by rwa [if_pos a]⟩
  by_cases a' : n < (count t b).1
  · refine .inr ⟨n - ((count t b).1 - 8), by omega, ?_⟩
    rwa [if_neg (by omega), if_neg (by omega), show (count t b).1 - 8 + ((count t b).1 - 8 + (place t b 11 - (count t b).1) +
      (n - ((count t b).1 - 8)) - ((count t b).1 - 8) - (place t b 11 - (count t b).1)) = n by omega]
  · refine .inl ⟨n - 8, by omega, ?_⟩
    rwa [if_neg (by omega), if_pos (by omega), show (count t b).1 - 8 + 8 + (n - 8 - ((count t b).1 - 8)) = n by omega]
theorem ordered_snd (b : Bool) (u : Vals) (n : ℕ) : (ordered t b u n).2 = (u n).2 := by
  simp only [ordered, cat, skip]
  split_ifs with a a'
  · rfl
  · omega
  · rw [show (count t b).2 - 32 + (n - ((count t b).2 - 32) - 0) = n by omega]
theorem card_rootsP (hZ : Sized t) (h : ¬ FitP t x) : #(rootsP t x) ≤ 2 ^ 22 := by
  simp only [FitP, not_forall] at h
  obtain ⟨b, j, hj, hc, n, hn, hne⟩ := h
  have w : (weighs t b).1 ≤ 2 ^ 22 := by
    have := four_le (t := t) b
    have := hZ.counts.2.2.2.2.2.2 b
    simp only [weighs]; omega
  refine (card_le_card fun r hr => ?_).trans ((fitSum_roots4 (weighs t b) 0 _ (ordered_fst hn hne)).trans w)
  simp only [rootsP, mem_filter, mem_univ, true_and] at hr ⊢
  exact hr b j hj hc
theorem card_badQ (hZ : Sized t) : #(badQ t x) ≤ 2 ^ 18 := by
  unfold badQ
  split_ifs with h
  · simp
  simp only [FitQ, not_forall] at h
  obtain ⟨j, hj, hc, n, hn, hne⟩ := h
  have w : (weighs t true).2 ≤ 2 ^ 18 := (Nat.sub_le _ _).trans hZ.counts.2.2.2.1
  have e : (weighs t true).2 = 2816 * t.candidates + t.macCount.2 := rfl
  rw [count_snd] at hn
  have hr : (∃ k < (weighs t true).2, (ordered t true (err t x true j) k).2 ≠ 0) ∨
      ∃ c < 16, (ordered t true (err t x true j) ((weighs t true).2 + c)).2 ≠ 0 := by
    simp only [ordered_snd, e]
    by_cases a : n < 2816 * t.candidates + t.macCount.2
    · exact .inl ⟨n, a, hne⟩
    · exact .inr ⟨n - (2816 * t.candidates + t.macCount.2), by omega, by rwa [Nat.add_sub_cancel' (not_lt.1 a)]⟩
  refine (card_le_card fun r hr => ?_).trans ((fitSum_roots8 (weighs t true) 0 _ hr).trans w)
  simp only [rootsQ, mem_filter, mem_univ, true_and] at hr ⊢
  exact hr j hj hc

theorem figure : ((2 ^ 22 + 7760 : ℕ) : ℝ) / (Moulin.P : ℝ) ^ 8 + ((2 ^ 18 : ℕ) : ℝ) / (q : ℝ) ^ 16 < 2 ^ (-329.2 : ℝ) := by
  have e : (2 : ℝ) ^ (-329.2 : ℝ) = 2 ^ (0.8 : ℝ) / 2 ^ 330 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have b : (1.74 : ℝ) ≤ 2 ^ (0.8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.8 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (0.8 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right b (by positivity))
  norm_num [Moulin.P, q]
theorem error {n1 n2 : ℕ} (h12 : n1 + n2 ≤ 7760) :
    ((2 ^ 22 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + (n1 : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + (n2 : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 +
      ((2 ^ 18 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add]
  calc _ ≤ ((2 ^ 22 + 7760 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 8 + ((2 ^ 18 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 :=
        add_le_add (ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _) le_rfl
    _ = .ofReal (((2 ^ 22 + 7760 : ℕ) : ℝ) / (Moulin.P : ℝ) ^ 8 + ((2 ^ 18 : ℕ) : ℝ) / (q : ℝ) ^ 16) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by norm_num [Moulin.P]),
          ENNReal.ofReal_div_of_pos (by norm_num [q]), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal figure.le

theorem counted (F : StopFacts) : Counted := by
  intro G t ok
  have hZ := F.sizes G t ok
  refine ⟨fun x γ hγ => ?_, ?_⟩
  · have hS := F.shapes G t ok γ hγ
    have W (v : ℕ) (e : (upTo t γ v).l = checked t γ) (e' : (upTo t γ v).l' = spent t γ) :=
      F.weighed G t ok (upTo t γ v) (values t x) (lists_of hS e e')
    refine ⟨?_, (W 1 rfl rfl).2.1, (W 2 rfl rfl).2.2.1, card_badQ hZ⟩
    unfold bad0
    split_ifs with h
    · refine (W 0 rfl rfl).1.trans (Nat.mul_le_mul_right _ ?_)
      show (checked t γ).length + (spent t γ).length + t.slots ≤ 2 ^ 22
      rw [checked_length hS, hS.lengths.2.2.2]
      exact hZ.claims
    · rw [card_product, card_univ]
      exact Nat.mul_le_mul_right _ (card_rootsP hZ h)
  · have c4 : (Fintype.card Kp : ℝ≥0∞) = (Moulin.P : ℝ≥0∞) ^ 8 := by
      rw [card_F4]; push_cast; rfl
    have c8 : (Fintype.card Kq : ℝ≥0∞) = (q : ℝ≥0∞) ^ 16 := by rw [card_F8]; push_cast; rfl
    have n0 : (Fintype.card Kp : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ n0 (ENNReal.natCast_ne_top _), c4, c8]
    have := hZ.check.2.2.2
    exact error (by omega)
end MoulinHelped.Adaptive.Packed.Halt
