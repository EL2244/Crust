import Gyre.Online.Proof.Plan
import Common.Regularity.Proof.CellsPieces
import Common.Ladder.Proof.Convolve
/-! # The chances that one coefficient passes a test, and products over coefficients -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {α : Type}

theorem mean_each_all {n : ℕ} (p : Fin n → PMF α) (E : Fin n → α → Prop) :
    mean (each n p) (fun v => ind (∀ i, E i (v i))) = ∏ i, mean (p i) fun a => ind (E i a) := by
  induction n with
  | zero => simp [each, Ladder.pmf_pure]
  | succ n ih =>
    rw [Ladder.each_succ, mean_bind, Fin.prod_univ_succ, ← ih, ← mean_mul_const]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_map, ← mean_mul]
    refine congrArg _ (funext fun v => ?_)
    rw [← ind_and, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

theorem count_mean_unif_ind [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] :
    mean (unif α) (fun a => ind (E a)) = (#{a | E a} : ℕ) / (Fintype.card α : ℝ≥0∞) := by
  rw [mean_unif, card_filter, Nat.cast_sum]
  refine congrArg (· / _) (sum_congr rfl fun a _ => ?_)
  by_cases h : E a <;> simp [ind, h]

theorem card_fin_Ico {n a b : ℕ} (h : b ≤ n) {E : Fin n → Prop} [DecidablePred E]
    (hE : ∀ v, E v ↔ a ≤ v.val ∧ v.val < b) : #{v | E v} = b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun v _ => v.val) (fun v hv => mem_Ico.2 ((hE v).1 (mem_filter.1 hv).2))
    (fun v _ w _ e => Fin.ext e) fun j hj => ?_
  have := mem_Ico.1 hj
  exact ⟨⟨j, by omega⟩, mem_filter.2 ⟨mem_univ _, (hE _).2 this⟩, rfl⟩
theorem card_val_Ico {a b : ℕ} (h : b ≤ q) {E : Fq → Prop} [DecidablePred E]
    (hE : ∀ v, E v ↔ a ≤ v.val ∧ v.val < b) : #{v | E v} = b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun v _ => v.val) (fun v hv => mem_Ico.2 ((hE v).1 (mem_filter.1 hv).2))
    (fun v _ w _ e => ZMod.val_injective q e) fun j hj => ?_
  have := mem_Ico.1 hj
  have e : ((j : ℕ) : Fq).val = j := ZMod.val_cast_of_lt (by omega)
  exact ⟨j, mem_filter.2 ⟨mem_univ _, (hE _).2 (by rw [e]; exact this)⟩, e⟩

/-- A coefficient of the response passes. -/
theorem z_rate : mean (interval (-524287) 1048575) (fun z => ind (((z : ℤ) : Fq).valMinAbs.natAbs < 524288 - 196)) =
    (1048183 : ℕ) / (1048576 : ℕ) := by
  rw [interval, mean_map', count_mean_unif_ind, Fintype.card_fin, card_fin_Ico (a := 196) (b := 1048379) (by norm_num)]
  intro v
  have := v.2
  rw [centred_of rfl (by omega) (by omega)]
  omega

/-- A coefficient of the low part passes. -/
theorem low_rate : mean (unif Fq) (fun u => ind (|lo u| < 261888 - 196)) = (16 * 523383 : ℕ) / (q : ℕ) := by
  rw [count_mean_unif_ind, ZMod.card, card_eq_sum_card_fiberwise (f := hi) (t := univ) fun _ _ => mem_univ _]
  have (a : ZMod 16) : #{s ∈ ({u | |lo u| < 261888 - 196} : Finset Fq) | hi s = a} = 523383 := by
    obtain ⟨_, _, _, -, hp⟩ := low_pieces a (e' := 0) (by norm_num)
    rw [← card_span (523776 * a.val + 0 - 261691) (n := 523383) (by norm_num [q])]
    refine congrArg _ (Finset.ext fun s => ?_)
    rw [← (hp 0 (by norm_num) s).2.2, mem_filter, mem_filter, and_iff_right (mem_univ s), and_comm, lowMark]
    simp only [Int.cast_zero, sub_zero]
    split_ifs with h
    · simp only [h, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [h, ne_eq, not_true_eq_false]
  simp only [this, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- An opened response lies in its window. -/
theorem psi_rate : mean (unif Fq) (fun x => ind (8 * 196 ≤ x.val ∧ x.val < q - 8 * 196)) = (8377281 : ℕ) / (q : ℕ) := by
  rw [count_mean_unif_ind, ZMod.card, card_val_Ico (a := 8 * 196) (b := q - 8 * 196) (Nat.sub_le _ _) fun _ => Iff.rfl]
  norm_num [q]

/-- An opened low part lies in its window, whatever the high bits. -/
theorem window_rate (w : ZMod 16) : mean (unif Fq) (fun x => ind (-261683 ≤ (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ∧
    (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ≤ 261682)) = (8373856 : ℕ) / (q : ℕ) := by
  have hw : w.val < 16 := ZMod.val_lt w
  rw [count_mean_unif_ind, ZMod.card, card_val_Ico (a := 3152 - w.val) (b := 8377008 - w.val) (by unfold q; omega)
    fun _ => by omega, show 8377008 - w.val - (3152 - w.val) = 8373856 by omega]

/-! ## Sizes -/
set_option exponentiation.threshold 2000 in
theorem kappaRange : KappaRange := by
  refine ⟨one_le_pow₀ (by norm_num [q]), ?_⟩
  have : 2 * (2 ^ 23) ^ 1280 ≤ 7 * 8380417 ^ 1280 := by decide +kernel
  rw [kappa, div_pow, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm]
  exact_mod_cast this
set_option exponentiation.threshold 2000 in
theorem normRate_le : normRate ≤ 196 / 1000 := by
  have : 1048183 ^ 1280 * (16 * 523383) ^ 1536 * 1000 ≤ 196 * ((2 ^ 20) ^ 1280 * 8380417 ^ 1536) := by decide +kernel
  rw [normRate, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast this
theorem normRate_nonneg : 0 ≤ normRate := by unfold normRate; positivity
set_option exponentiation.threshold 2000 in
theorem viewRate_le : ((8377281 : ℝ) / q) ^ 1280 * ((8373856 : ℝ) / q) ^ 1536 ≤ 19 / 100 := by
  have : 8377281 ^ 1280 * 8373856 ^ 1536 * 100 ≤ 19 * (8380417 ^ 1280 * 8380417 ^ 1536) := by decide +kernel
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast this
/-- `208 L` rounds that each stand with chance at least `1/L` all fail with chance at most `2^-300`. -/
theorem rounds_fail {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1 - 1 / L) : x ^ (208 * L) ≤ 1 / 2 ^ 300 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc x ^ (208 * L) ≤ Real.exp (-(1 / L)) ^ (208 * L) :=
        pow_le_pow_left₀ x0 (hx.trans (by linarith [Real.add_one_le_exp (-(1 / (L : ℝ)))])) _
    _ = Real.exp (-208) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    _ ≤ Real.exp (-(300 * Real.log 2)) := Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
    _ = 1 / 2 ^ 300 := by
      rw [Real.exp_neg, show (300 : ℝ) = (300 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
end Gyre.Online
