import MoulinTracked.Proof.Lines35.ExpandGen
import MoulinTracked.Proof.Lines35.ZeroPack
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Zero

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

def iL (l : Fin 4 → Bool) : ℕ := ∑ x, if l x then 1 else 0
def jH (t : ℕ) (m : (Fin 89 → Bool) × Bool) : ℕ := (if m.2 then 21 else 0) + ∑ x : Fin 89, if m.1 x then wt t x else 0

lemma c_half : ∀ t < 3, 21 + ∑ x : Fin 89, wt t x = 2 * half t := by decide +kernel
lemma c_c1 : ∀ i < 5, (univ.filter fun l => iL l = i).card = c1 i := by decide +kernel
lemma iL_lt : ∀ l, iL l < 5 := by decide +kernel

lemma jH_le {t : ℕ} (ht : t < 3) (m : (Fin 89 → Bool) × Bool) : jH t m < 2 * half t + 1 := by
  have : ∑ x : Fin 89, (if m.1 x then wt t x else 0) ≤ ∑ x : Fin 89, wt t x := sum_le_sum fun x _ => by split_ifs <;> simp
  have := c_half t ht
  unfold jH; split_ifs <;> omega

lemma gen_eq (t : ℕ) : gen t = ∑ m : (Fin 89 → Bool) × Bool, 1 * (2 ^ 96) ^ jH t m := by
  have e1 : ((List.range 89).map fun j => 1 + 2 ^ (96 * wt t j)).prod = ∏ x : Fin 89, ∑ b : Bool, (2 ^ 96) ^ if b then wt t x else 0 := by
    rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.prod_univ_eq_prod_range (fun j => 1 + 2 ^ (96 * wt t j))]
    exact prod_congr rfl fun x _ => by rw [Fintype.sum_bool, if_pos rfl, if_neg (by simp), pow_zero, pow_mul, add_comm]
  rw [gen, e1, prod_univ_sum, Fintype.piFinset_univ, Fintype.sum_prod_type_right, Fintype.sum_bool, pow_mul, add_mul, one_mul,
    mul_sum, add_comm]
  simp only [jH, one_mul, if_true, Bool.false_eq_true, if_false, zero_add, pow_add, prod_pow_eq_pow_sum]

lemma count_digit {Ω : Type} [Fintype Ω] (s : Ω → ℕ) {x : ℕ} (h : Fintype.card Ω < x) (n : ℕ) :
    (∑ ω, 1 * x ^ s ω) / x ^ n % x = (univ.filter fun ω => s ω = n).card := by
  rw [digit_sum univ (fun _ => 1) s (by simpa using h), card_eq_sum_ones]

lemma getD_range (f : ℕ → ℕ) {n j : ℕ} (h : j < n) : ((List.range n).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

lemma cnts_eq (t : ℕ) {j : ℕ} (hj : j < 2 * half t + 1) : (cnts t).getD j 0 = (univ.filter fun m => jH t m = j).card := by
  have hc : Fintype.card ((Fin 89 → Bool) × Bool) < 2 ^ 96 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  refine (getD_range _ hj).trans ?_
  rw [Nat.shiftRight_eq_div_pow, pow_mul, gen_eq]
  exact count_digit (jH t) hc j

lemma sum_fiber {Ω : Type} [Fintype Ω] (s : Ω → ℕ) {N : ℕ} (hs : ∀ ω, s ω < N) (F : ℕ → ℝ) :
    ∑ ω, F (s ω) = ∑ j ∈ range N, ((univ.filter fun ω => s ω = j).card : ℝ) * F j := by
  rw [← sum_fiberwise_of_maps_to (t := range N) (g := s) fun ω _ => mem_range.2 (hs ω)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => F j) fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, nsmul_eq_mul]

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

structure Typ (G : PLines ι Pt 93) (a : ι) (t : ℕ) : Prop where
  lt : t < 3
  low : G.low = 4
  h : G.h = 2
  σ : G.σt = √2575222
  w : ∀ x : Fin 89, G.w a (Fin.natAdd 4 x) = wt t x

lemma tl_flip (G : PLines ι Pt 93) (a : ι) (σ : Fin 93 → Bool) (b : Bool) :
    G.tl a (σ, false, b) = G.tl a (fun x => !σ x, true, !b) := by
  have e1 : ∑ x : Fin 93, (if x.val < G.low then (if (!σ x) = true then (1 : ℝ) else -1) else 0) =
      -∑ x : Fin 93, (if x.val < G.low then (if σ x = true then (1 : ℝ) else -1) else 0) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by rw [Names.ite_not]; split_ifs <;> simp
  have e2 : ∑ x : Fin 93, (if x.val < G.low then 0 else (G.w a x : ℝ) * (if (!σ x) = true then (1 : ℝ) else -1)) =
      -∑ x : Fin 93, (if x.val < G.low then 0 else (G.w a x : ℝ) * (if σ x = true then (1 : ℝ) else -1)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by rw [Names.ite_not]; split_ifs <;> simp
  simp only [PLines.tl, e1, e2, Names.ite_not b]
  simp only [Bool.false_eq_true, if_false, if_true]
  ring

lemma tl_val {G : PLines ι Pt 93} {a : ι} {t : ℕ} (hG : Typ G a t) (l : Fin 4 → Bool) (m : Fin 89 → Bool) (b : Bool) :
    G.tl a (Fin.append l m, true, b) / G.σt = tv t (iL l, jH t (m, b)) := by
  have e1 : ∑ x : Fin (4 + 89), (if x.val < 4 then (if Fin.append l m x = true then (1 : ℝ) else -1) else 0) = 2 * iL l - 4 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, add_zero, iL, Fin.sum_univ_four]
    push_cast
    split_ifs <;> norm_num
  have e2 : ∑ x : Fin (4 + 89), (if x.val < 4 then 0 else (G.w a x : ℝ) * (if Fin.append l m x = true then (1 : ℝ) else -1)) =
      2 * (∑ x : Fin 89, if m x then wt t x else 0 : ℕ) - (∑ x : Fin 89, wt t x : ℕ) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_right, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, zero_add, hG.w]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  have e3 : ((∑ x : Fin 89, wt t x : ℕ) : ℝ) = 2 * half t - 21 := by
    have := congrArg (Nat.cast : ℕ → ℝ) (c_half t hG.lt)
    rw [Nat.cast_add, Nat.cast_mul] at this
    simp only [Nat.cast_ofNat] at this
    linarith
  rw [hG.σ, tv]
  congr 1
  unfold PLines.tl
  rw [hG.low, hG.h]
  refine Eq.trans (b := (40 + (2 * iL l - 4)) / 2 * (21 * (if b then (1 : ℝ) else -1) +
    (2 * (∑ x : Fin 89, if m x then wt t x else 0 : ℕ) - (2 * half t - 21)))) (by rw [← e3, ← e1, ← e2]; simp) ?_
  rw [show jH t (m, b) = (if b then 21 else 0) + ∑ x : Fin 89, if m x then wt t x else 0 from rfl]
  generalize (∑ x : Fin 89, if m x then wt t x else 0 : ℕ) = S
  generalize iL l = I
  cases b <;> simp [uu] <;> ring

lemma sum_coins {G : PLines ι Pt 93} {a : ι} {t : ℕ} (hG : Typ G a t) (F : ℝ → ℝ) :
    ∑ ω : LCoin 93, F (G.tl a ω / G.σt) = 2 * ∑ p ∈ idx t, (nn t p : ℝ) * F (tv t p) := by
  let fl : (Fin 93 → Bool) × Bool ≃ (Fin 93 → Bool) × Bool :=
    ⟨fun ω => (fun x => !ω.1 x, !ω.2), fun ω => (fun x => !ω.1 x, !ω.2), fun ω => by simp, fun ω => by simp⟩
  have e1 : ∑ ω : LCoin 93, F (G.tl a ω / G.σt) = 2 * ∑ ω : (Fin 93 → Bool) × Bool, F (G.tl a (ω.1, true, ω.2) / G.σt) := by
    have : ∑ ω : (Fin 93 → Bool) × Bool, F (G.tl a (ω.1, false, ω.2) / G.σt) =
        ∑ ω : (Fin 93 → Bool) × Bool, F (G.tl a (ω.1, true, ω.2) / G.σt) :=
      Fintype.sum_equiv fl _ _ fun ω => by rw [tl_flip]; rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  have e2 : ∑ ω : (Fin 93 → Bool) × Bool, F (G.tl a (ω.1, true, ω.2) / G.σt) =
      ∑ l : Fin 4 → Bool, ∑ m : (Fin 89 → Bool) × Bool, F (tv t (iL l, jH t m)) := by
    rw [Fintype.sum_prod_type, ← (Fin.appendEquiv 4 89).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun b _ => congrArg F (tl_val hG l m b)
  rw [e1, e2, sum_fiber iL iL_lt fun i => ∑ m : (Fin 89 → Bool) × Bool, F (tv t (i, jH t m)), idx, sum_product]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  rw [sum_fiber (jH t) (jH_le hG.lt) fun j => F (tv t (i, j)), c_c1 i (mem_range.1 hi), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [nn, cnts_eq t (mem_range.1 hj), Nat.cast_mul, mul_assoc]

theorem line_X {G : PLines ι Pt 93} {a : ι} {t : ℕ} (hG : Typ G a t) {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (n : ℕ) :
    ∑ k ∈ range n, Gen.dl G ρ a k ^ 2 ≤ 980 / 2 ^ 40 := by
  have hc : chk t 980 = true := by
    have := hG.lt
    interval_cases t
    exacts [chk0, chk1, chk2]
  have hs : HasSum (fun k => lc G ρ a ∅ k ^ 2)
      (∑ p ∈ idx t, ∑ q ∈ idx t, (nn t p * nn t q : ℝ) / 2 ^ 188 * mehler (24 / 25) (tv t p) (tv t q)) := by
    refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr (hasSum_sum fun p _ => hasSum_sum fun q _ =>
      (herm_mehler (24 / 25) (tv t p) (tv t q) (by norm_num) (by norm_num)).mul_left ((nn t p * nn t q : ℝ) / 2 ^ 188))
    have hcard : (Fintype.card (LCoin 93) : ℝ) = 2 * 2 ^ 94 := by simp [LCoin]; norm_num
    simp only [lc, chiT, prod_empty, one_mul]
    rw [sum_coins hG (h k), hcard, mul_div_mul_left _ _ two_ne_zero, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hρ,
      div_pow _ (2 ^ 94 : ℝ), pow_two (∑ p ∈ idx t, _), sum_mul_sum, sum_div, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have h1 := (sum_le_hasSum (range (n + 1)) (fun k _ => sq_nonneg _) hs).trans (mehler_le hc)
  have h2 : ∑ k ∈ range (n + 1), lc G ρ a ∅ k ^ 2 = ∑ k ∈ range (n + 1), Gen.dl G ρ a k ^ 2 + 1 := by
    rw [sum_range_succ', sum_range_succ', lc_zero]
    simp [Gen.dl]
  have h3 : ∑ k ∈ range n, Gen.dl G ρ a k ^ 2 ≤ ∑ k ∈ range (n + 1), Gen.dl G ρ a k ^ 2 := by
    rw [sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
  push_cast at h1
  linarith

end MoulinTracked.Proof.Lines35.Zero
