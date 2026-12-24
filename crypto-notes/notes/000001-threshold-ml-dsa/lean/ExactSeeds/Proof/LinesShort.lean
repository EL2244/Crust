import ExactSeeds.Proof.LinesFill
import ExactSeeds.Proof.DeltaTail
/-! # The chance that too few lines are kept -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset ExactSeeds.Lines
open Common hiding shown
open scoped ENNReal

/-- The number of vectors whose dropped places form the set `S`. -/
theorem card_dropped {α : Type} [Fintype α] (keep : α → Prop) (n : ℕ) (S : Finset (Fin n)) :
    #{s : Fin n → α | ({i | ¬ keep (s i)} : Finset (Fin n)) = S} = #{a | ¬ keep a} ^ #S * #{a | keep a} ^ (n - #S) := by
  have e : ({s : Fin n → α | ({i | ¬ keep (s i)} : Finset (Fin n)) = S} : Finset _) =
      Fintype.piFinset fun i => if i ∈ S then ({a | ¬ keep a} : Finset α) else ({a | keep a} : Finset α) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  rw [e, Fintype.card_piFinset]
  simp only [apply_ite card]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
/-- An exact binomial tail bounds the chance of a shortfall. -/
theorem short_le {α : Type} [Fintype α] [Nonempty α] (keep : α → Prop) {a b n N : ℕ} (hb : Fintype.card α = b)
    (ha : #{x | keep x} + a = b) (hN : N ≤ n)
    (h : b ^ n * 2 ^ 100 ≤ 2 ^ 30 * b ^ n + lowCount a b n (n - N) * 2 ^ 100) :
    (unif (Fin n → α)).toOuterMeasure {s | #{i | keep (s i)} < N} ≤ 1 / 2 ^ 70 := by
  have b0 : 0 < b := hb ▸ Fintype.card_pos
  have hd : #{x | ¬ keep x} = a := by
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) keep
    rw [card_univ, hb, ← ha] at this
    exact Nat.add_left_cancel this
  have hk : #{x | keep x} = b - a := by omega
  have hc : #{s : Fin n → α | #{i | keep (s i)} < N} = ∑ S : Finset (Fin n) with n - N < #(S ∩ univ), a ^ #S * (b - a) ^ (n - #S) := by
    rw [card_eq_sum_card_fiberwise (t := {S : Finset (Fin n) | n - N < #(S ∩ univ)})
      (f := fun s => ({i | ¬ keep (s i)} : Finset (Fin n)))]
    · refine sum_congr rfl fun S hS => ?_
      rw [← hd, hd, ← hk, ← hd, ← card_dropped keep n S]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, inter_univ, and_iff_right_iff_imp] at hS ⊢
      intro e
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => keep (s i)
      rw [e, card_univ, Fintype.card_fin] at this; omega
    · intro s hs
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => keep (s i)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, inter_univ, card_univ, Fintype.card_fin] at hs this ⊢
      omega
  have hp : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hr : (#{s : Fin n → α | #{i | keep (s i)} < N} : ℝ) / (b : ℝ) ^ n = tail n (n - N) (a / b) := by
    have := sum_setWeight_gt (a / b : ℝ) (univ : Finset (Fin n)) (n - N)
    rw [card_univ, Fintype.card_fin] at this
    rw [← this, hc, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun S _ => ?_
    have hS : #S ≤ n := by simpa using card_le_univ S
    have h1 : (1 : ℝ) - a / b = (b - a) / b := by field_simp
    have h2 : (b : ℝ) ^ n = b ^ #S * b ^ (n - #S) := by rw [← pow_add]; congr 1; omega
    rw [setWeight, Fintype.card_fin, h1, h2, div_pow, div_pow]
    push_cast [Nat.cast_sub (show a ≤ b by omega)]
    field_simp
  have ht := tail_le_of b0 (by omega) h
  rw [← hr, div_le_div_iff₀ hp (by positivity)] at ht
  have hn : #{s : Fin n → α | #{i | keep (s i)} < N} * 2 ^ 70 ≤ b ^ n := by
    have : (#{s : Fin n → α | #{i | keep (s i)} < N} : ℝ) * 2 ^ 70 ≤ (b : ℝ) ^ n := by push_cast at ht; linarith
    exact_mod_cast this
  rw [unif_event, Fintype.card_fun, hb, Fintype.card_fin, ENNReal.div_le_iff (by simp [b0.ne']) (by simp), one_div,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hn

theorem shortfall : Shortfall := by
  refine ⟨fun k h1 h2 x hx => ?_, fun b x hx => ?_⟩
  · have e : ∀ s : Fq, window k s ≠ 0 ↔ 2 ^ 20 ≤ s.val + k ∧ s.val + k < 2 ^ 23 := fun s => by
      have : s.val < 8380417 := ZMod.val_lt s
      unfold window; omega
    have c : #{s : Fq | window k s ≠ 0} + 1040385 = 8380417 := by
      simp only [e]; rw [card_shift q k (2 ^ 20) (2 ^ 23) h2 (by show _ ≤ 8380417 + k; omega)]; norm_num
    have t : ∀ x ∈ [((1620, 1280) : ℕ × ℕ), (1010, 768), (700, 512)], x.2 ≤ x.1 ∧ 8380417 ^ x.1 * 2 ^ 100 ≤
        2 ^ 30 * 8380417 ^ x.1 + lowCount 1040385 8380417 x.1 (x.1 - x.2) * 2 ^ 100 := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      decide +kernel
    convert short_le (fun s : Fq => window k s ≠ 0) (ZMod.card q) (by convert c) (t x hx).1 (t x hx).2
  · have e : ∀ s : Fp, shown b (s.val + 3) ≠ none ↔ 64 ≤ s.val + 3 ∧ s.val + 3 < 1024 := fun s => by
      have := ZMod.val_lt s
      unfold shown
      split_ifs <;> simp <;> omega
    have c : #{s : Fp | shown b (s.val + 3) ≠ none} + 61 = 1021 := by
      simp only [e]; rw [card_shift 1021 3 64 1024 (by omega) (by omega)]
    have t : ∀ x ∈ [((3150, 2816) : ℕ × ℕ), (120, 75), (56, 26), (42, 15)], x.2 ≤ x.1 ∧ 1021 ^ x.1 * 2 ^ 100 ≤
        2 ^ 30 * 1021 ^ x.1 + lowCount 61 1021 x.1 (x.1 - x.2) * 2 ^ 100 := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      decide +kernel
    convert short_le (fun s : Fp => shown b (s.val + 3) ≠ none) (ZMod.card 1021) (by convert c) (t x hx).1 (t x hx).2
end ExactSeeds.Proof
