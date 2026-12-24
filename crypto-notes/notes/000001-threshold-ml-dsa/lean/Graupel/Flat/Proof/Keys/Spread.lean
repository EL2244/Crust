import Graupel.Flat.Proof.Plan.Lower
import Graupel.Proof.HeadCloseCount
import Graupel.Proof.HeadCoverUnit
import Common.Tools.Mean
/-! # Flat Graupel: no value of a gate key is heavy -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Head.Cov (wsum signed rowsA rowsB sumA sumB)
open scoped ENNReal

/-- The mean of a product over the entries of a uniform table. -/
theorem mean_table {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [inst : Fintype (ι → β)] (F : ι → β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun x => ∏ i, F i (x i)) = ∏ i, mean (unif β) (F i) := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  simp only [mean_unif, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem ind_all {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases h : ∀ i, E i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]

namespace Entry
/-- The residue of an integer modulo P. -/
def rem (z : ℤ) : ℕ := (z % 769).toNat
/-- The sum of the four residues behind an entry. -/
def total (x : (ZP × ZP) × ZP × ZP) : ℕ :=
  rem (step0 x.1.1) + rem (step1 x.1.2) + (rem (32 * step0 x.2.1) + rem (32 * step1 x.2.2))
/-- The counts of all sums, as digits in base B. -/
def gen (B : ℕ) : ℕ := wsum (fun z => B ^ rem z) (signed rowsA) * wsum (fun z => B ^ rem z) (signed rowsB) *
  (wsum (fun z => B ^ rem (32 * z)) (signed rowsA) * wsum (fun z => B ^ rem (32 * z)) (signed rowsB))
theorem four {α : Type} [Fintype α] (B : ℕ) (a b c d : α → ℕ) :
    (∑ x, B ^ a x) * (∑ x, B ^ b x) * ((∑ x, B ^ c x) * ∑ x, B ^ d x) =
      ∑ x : (α × α) × α × α, B ^ (a x.1.1 + b x.1.2 + (c x.2.1 + d x.2.2)) := by
  rw [sum_mul_sum, sum_mul_sum _ _ (fun x => B ^ c x), ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sum_mul_sum,
    ← Fintype.sum_prod_type']
  exact sum_congr rfl fun x _ => by simp only [pow_add]
theorem gen_eq (B : ℕ) : gen B = ∑ x, B ^ total x :=
  (congrArg₂ _ (congrArg₂ _ (sumA fun z => B ^ rem z) (sumB fun z => B ^ rem z))
    (congrArg₂ _ (sumA fun z => B ^ rem (32 * z)) (sumB fun z => B ^ rem (32 * z)))).symm.trans (four B ..)
def digit (n i : ℕ) : ℕ := n >>> (40 * i) % 2 ^ 40
def heavy (n : ℕ) : Bool := (List.range 769).all fun v =>
  digit n v + digit n (v + 769) + digit n (v + 1538) + digit n (v + 2307) ≤ 484321864
theorem heavy_gen : heavy (gen (2 ^ 40)) = true := by decide +kernel
theorem card_draws : Fintype.card ((ZP × ZP) × ZP × ZP) = 769 ^ 4 := by simp [ZMod.card, P]
theorem digit_gen (i : ℕ) : digit (gen (2 ^ 40)) i = #{x | total x = i} := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, gen_eq]
  exact Proof.Head.Count.digit_sum total _ i (card_draws.trans_lt (by norm_num))
theorem rem_cast (z : ℤ) : (rem z : ZP) = z := by
  rw [← Int.cast_natCast, rem, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact ZMod.intCast_mod z 769
theorem rem_lt (z : ℤ) : rem z < 769 := by unfold rem; omega
theorem heavy_at {n v : ℕ} (h : heavy n = true) (lt : v < 769) :
    digit n v + digit n (v + 769) + digit n (v + 1538) + digit n (v + 2307) ≤ 484321864 :=
  of_decide_eq_true (List.all_eq_true.1 h v (List.mem_range.2 lt))
theorem four_cards {α : Type} [Fintype α] (f : α → ℕ) (E : α → Prop) (v : ℕ) (h : ∀ x, E x → f x % 769 = v ∧ f x < 3076) :
    {x | E x}.encard ≤ (#{x | f x = v} + #{x | f x = v + 769} + #{x | f x = v + 1538} + #{x | f x = v + 2307} : ℕ) := by
  rw [← coe_filter_univ, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have := h x (mem_filter.1 hx).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  omega
theorem total_mod {v : ZP} {x : (ZP × ZP) × ZP × ZP}
    (h : ((Rejection.unitValue x.1 + 32 * Rejection.unitValue x.2 : ℤ) : ZP) = v) : total x % 769 = v.val ∧ total x < 3076 := by
  have e : (total x : ZP) = v := by
    rw [← h]
    simp only [total, Nat.cast_add, rem_cast, Rejection.unitValue]
    push_cast; ring
  have := rem_lt (step0 x.1.1); have := rem_lt (step1 x.1.2); have := rem_lt (32 * step0 x.2.1)
  have := rem_lt (32 * step1 x.2.2)
  exact ⟨by rw [← e, ZMod.val_natCast], by unfold total; omega⟩
theorem mean_le (v : ZP) : mean (unif ((ZP × ZP) × ZP × ZP))
    (fun x => ind (((Rejection.unitValue x.1 + 32 * Rejection.unitValue x.2 : ℤ) : ZP) = v)) ≤
      .ofReal (484321864 / 769 ^ 4) := by
  have h := heavy_at heavy_gen v.val_lt
  rw [digit_gen, digit_gen, digit_gen, digit_gen] at h
  refine (mean_unif_set _ 484321864 ((four_cards total _ v.val fun x => total_mod).trans (Nat.cast_le.2 h))).trans
    (le_of_eq ?_)
  rw [card_draws, ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num
theorem figure : (484321864 / 769 ^ 4 : ℝ) ^ 42 ≤ 2 ^ (-398.5 : ℝ) := by
  have e : (2 : ℝ) ^ (-398.5 : ℝ) = √2 / 2 ^ 399 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have r : (1.2 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [e]
  refine le_trans ?_ (div_le_div_of_nonneg_right r (by positivity))
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (484321864 ^ 42 * 2 ^ 399 * 5 : ℕ) ≤ 6 * (769 ^ 4) ^ 42 := by decide +kernel
  have : (484321864 ^ 42 * 2 ^ 399 * 5 : ℝ) ≤ 6 * (769 ^ 4) ^ 42 := by exact_mod_cast this
  generalize (484321864 ^ 42 * 2 ^ 399 : ℝ) = a, ((769 ^ 4) ^ 42 : ℝ) = b at this ⊢
  linarith
end Entry

theorem spread : Spread := fun gk => by
  rw [← mean_ind_eq, gateKeys, mean_map]
  simp only [funext_iff, ind_all]
  rw [mean_table fun n (x : (ZP × ZP) × ZP × ZP) =>
    ind (((Rejection.unitValue x.1 + 32 * Rejection.unitValue x.2 : ℤ) : ZP) = gk n)]
  refine (prod_le_prod' fun n _ => Entry.mean_le (gk n)).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal Entry.figure
end Graupel.Flat.Signer
