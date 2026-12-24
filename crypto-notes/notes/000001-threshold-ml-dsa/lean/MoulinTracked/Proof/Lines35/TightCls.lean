import MoulinTracked.Proof.Lines35.SharpTab
import MoulinTracked.Proof.Lines35.TightC0
import MoulinTracked.Proof.Lines35.TightC1
import MoulinTracked.Proof.Lines35.TightC10
import MoulinTracked.Proof.Lines35.TightC11
import MoulinTracked.Proof.Lines35.TightC12
import MoulinTracked.Proof.Lines35.TightC13
import MoulinTracked.Proof.Lines35.TightC14
import MoulinTracked.Proof.Lines35.TightC15
import MoulinTracked.Proof.Lines35.TightC16
import MoulinTracked.Proof.Lines35.TightC17
import MoulinTracked.Proof.Lines35.TightC18
import MoulinTracked.Proof.Lines35.TightC19
import MoulinTracked.Proof.Lines35.TightC2
import MoulinTracked.Proof.Lines35.TightC20
import MoulinTracked.Proof.Lines35.TightC21
import MoulinTracked.Proof.Lines35.TightC22
import MoulinTracked.Proof.Lines35.TightC23
import MoulinTracked.Proof.Lines35.TightC24
import MoulinTracked.Proof.Lines35.TightC25
import MoulinTracked.Proof.Lines35.TightC26
import MoulinTracked.Proof.Lines35.TightC27
import MoulinTracked.Proof.Lines35.TightC28
import MoulinTracked.Proof.Lines35.TightC29
import MoulinTracked.Proof.Lines35.TightC3
import MoulinTracked.Proof.Lines35.TightC30
import MoulinTracked.Proof.Lines35.TightC31
import MoulinTracked.Proof.Lines35.TightC32
import MoulinTracked.Proof.Lines35.TightC33
import MoulinTracked.Proof.Lines35.TightC34
import MoulinTracked.Proof.Lines35.TightC35
import MoulinTracked.Proof.Lines35.TightC36
import MoulinTracked.Proof.Lines35.TightC37
import MoulinTracked.Proof.Lines35.TightC38
import MoulinTracked.Proof.Lines35.TightC39
import MoulinTracked.Proof.Lines35.TightC4
import MoulinTracked.Proof.Lines35.TightC40
import MoulinTracked.Proof.Lines35.TightC41
import MoulinTracked.Proof.Lines35.TightC42
import MoulinTracked.Proof.Lines35.TightC5
import MoulinTracked.Proof.Lines35.TightC6
import MoulinTracked.Proof.Lines35.TightC7
import MoulinTracked.Proof.Lines35.TightC8
import MoulinTracked.Proof.Lines35.TightC9
import MoulinTracked.Proof.Lines35.TightCnt
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 4000

namespace MoulinTracked.Proof.Lines35.Tight

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab MoulinTracked.Proof.Lines35.Sharp

def tot (s : ℕ) : ℕ := if s = 0 then 19611766704239502932 else 268251932540024

lemma cnt_eq (s lo n lo' m : ℕ) : cnt s lo n lo' m = ∑ b ∈ Ico lo (lo + n), ∑ c ∈ Ico lo' (lo' + m),
    ∑ a ∈ range 35, ∑ d ∈ range 35, one s a b c d := by
  rw [cnt]
  simp only [force_eq, sumTo_eq, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_eq]

lemma total {s : ℕ} (hs : s < 2) : ∑ b ∈ range 35, ∑ c ∈ range 35, ∑ a ∈ range 35, ∑ d ∈ range 35, one s a b c d = tot s := by
  have sb : ∀ f : ℕ → ℕ, ∑ i ∈ range 35, f i = ∑ i ∈ Ico 0 (0 + 4), f i +
      ∑ i ∈ Ico 4 (4 + 4), f i +
      ∑ i ∈ Ico 8 (8 + 4), f i +
      ∑ i ∈ Ico 12 (12 + 4), f i +
      ∑ i ∈ Ico 16 (16 + 4), f i +
      ∑ i ∈ Ico 20 (20 + 1), f i +
      ∑ i ∈ Ico 21 (21 + 1), f i +
      ∑ i ∈ Ico 22 (22 + 4), f i +
      ∑ i ∈ Ico 26 (26 + 4), f i +
      ∑ i ∈ Ico 30 (30 + 4), f i +
      ∑ i ∈ Ico 34 (34 + 1), f i := fun f => by
    rw [sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), range_eq_Ico]
  have sp : ∀ f : ℕ → ℕ, ∑ i ∈ range 35, f i = ∑ i ∈ Ico 0 (0 + 9), f i +
      ∑ i ∈ Ico 9 (9 + 9), f i +
      ∑ i ∈ Ico 18 (18 + 3), f i +
      ∑ i ∈ Ico 21 (21 + 1), f i +
      ∑ i ∈ Ico 22 (22 + 9), f i +
      ∑ i ∈ Ico 31 (31 + 4), f i := fun f => by
    rw [sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), range_eq_Ico]
  rw [sb]
  simp only [sp fun c => ∑ a ∈ range 35, ∑ d ∈ range 35, one s a _ c d, sum_add_distrib, ← cnt_eq]
  have h_0_0 := c_0_0
  have h_0_9 := c_0_9
  have h_0_18 := c_0_18
  have h_0_21 := c_0_21
  have h_0_22 := c_0_22
  have h_0_31 := c_0_31
  have h_4_0 := c_4_0
  have h_4_9 := c_4_9
  have h_4_18 := c_4_18
  have h_4_21 := c_4_21
  have h_4_22 := c_4_22
  have h_4_31 := c_4_31
  have h_8_0 := c_8_0
  have h_8_9 := c_8_9
  have h_8_18 := c_8_18
  have h_8_21 := c_8_21
  have h_8_22 := c_8_22
  have h_8_31 := c_8_31
  have h_12_0 := c_12_0
  have h_12_9 := c_12_9
  have h_12_18 := c_12_18
  have h_12_21 := c_12_21
  have h_12_22 := c_12_22
  have h_12_31 := c_12_31
  have h_16_0 := c_16_0
  have h_16_9 := c_16_9
  have h_16_18 := c_16_18
  have h_16_21 := c_16_21
  have h_16_22 := c_16_22
  have h_16_31 := c_16_31
  have h_20_0 := c_20_0
  have h_20_9 := c_20_9
  have h_20_18 := c_20_18
  have h_20_21 := c_20_21
  have h_20_22 := c_20_22
  have h_20_31 := c_20_31
  have h_21_0 := c_21_0
  have h_21_9 := c_21_9
  have h_21_18 := c_21_18
  have h_21_21 := c_21_21
  have h_21_22 := c_21_22
  have h_21_31 := c_21_31
  have h_22_0 := c_22_0
  have h_22_9 := c_22_9
  have h_22_18 := c_22_18
  have h_22_21 := c_22_21
  have h_22_22 := c_22_22
  have h_22_31 := c_22_31
  have h_26_0 := c_26_0
  have h_26_9 := c_26_9
  have h_26_18 := c_26_18
  have h_26_21 := c_26_21
  have h_26_22 := c_26_22
  have h_26_31 := c_26_31
  have h_30_0 := c_30_0
  have h_30_9 := c_30_9
  have h_30_18 := c_30_18
  have h_30_21 := c_30_21
  have h_30_22 := c_30_22
  have h_30_31 := c_30_31
  have h_34_0 := c_34_0
  have h_34_9 := c_34_9
  have h_34_18 := c_34_18
  have h_34_21 := c_34_21
  have h_34_22 := c_34_22
  have h_34_31 := c_34_31
  simp only [Bool.and_eq_true, Nat.beq_eq] at h_0_0 h_0_9 h_0_18 h_0_21 h_0_22 h_0_31 h_4_0 h_4_9 h_4_18 h_4_21 h_4_22 h_4_31 h_8_0 h_8_9 h_8_18 h_8_21 h_8_22 h_8_31 h_12_0 h_12_9 h_12_18 h_12_21 h_12_22 h_12_31 h_16_0 h_16_9 h_16_18 h_16_21 h_16_22 h_16_31 h_20_0 h_20_9 h_20_18 h_20_21 h_20_22 h_20_31 h_21_0 h_21_9 h_21_18 h_21_21 h_21_22 h_21_31 h_22_0 h_22_9 h_22_18 h_22_21 h_22_22 h_22_31 h_26_0 h_26_9 h_26_18 h_26_21 h_26_22 h_26_31 h_30_0 h_30_9 h_30_18 h_30_21 h_30_22 h_30_31 h_34_0 h_34_9 h_34_18 h_34_21 h_34_22 h_34_31
  interval_cases s
  · rw [h_0_0.1, h_0_9.1, h_0_18.1, h_0_21.1, h_0_22.1, h_0_31.1, h_4_0.1, h_4_9.1, h_4_18.1, h_4_21.1, h_4_22.1, h_4_31.1, h_8_0.1, h_8_9.1, h_8_18.1, h_8_21.1, h_8_22.1, h_8_31.1, h_12_0.1, h_12_9.1, h_12_18.1, h_12_21.1, h_12_22.1, h_12_31.1, h_16_0.1, h_16_9.1, h_16_18.1, h_16_21.1, h_16_22.1, h_16_31.1, h_20_0.1, h_20_9.1, h_20_18.1, h_20_21.1, h_20_22.1, h_20_31.1, h_21_0.1, h_21_9.1, h_21_18.1, h_21_21.1, h_21_22.1, h_21_31.1, h_22_0.1, h_22_9.1, h_22_18.1, h_22_21.1, h_22_22.1, h_22_31.1, h_26_0.1, h_26_9.1, h_26_18.1, h_26_21.1, h_26_22.1, h_26_31.1, h_30_0.1, h_30_9.1, h_30_18.1, h_30_21.1, h_30_22.1, h_30_31.1, h_34_0.1, h_34_9.1, h_34_18.1, h_34_21.1, h_34_22.1, h_34_31.1]
    rfl
  · rw [h_0_0.2, h_0_9.2, h_0_18.2, h_0_21.2, h_0_22.2, h_0_31.2, h_4_0.2, h_4_9.2, h_4_18.2, h_4_21.2, h_4_22.2, h_4_31.2, h_8_0.2, h_8_9.2, h_8_18.2, h_8_21.2, h_8_22.2, h_8_31.2, h_12_0.2, h_12_9.2, h_12_18.2, h_12_21.2, h_12_22.2, h_12_31.2, h_16_0.2, h_16_9.2, h_16_18.2, h_16_21.2, h_16_22.2, h_16_31.2, h_20_0.2, h_20_9.2, h_20_18.2, h_20_21.2, h_20_22.2, h_20_31.2, h_21_0.2, h_21_9.2, h_21_18.2, h_21_21.2, h_21_22.2, h_21_31.2, h_22_0.2, h_22_9.2, h_22_18.2, h_22_21.2, h_22_22.2, h_22_31.2, h_26_0.2, h_26_9.2, h_26_18.2, h_26_21.2, h_26_22.2, h_26_31.2, h_30_0.2, h_30_9.2, h_30_18.2, h_30_21.2, h_30_22.2, h_30_31.2, h_34_0.2, h_34_9.2, h_34_18.2, h_34_21.2, h_34_22.2, h_34_31.2]
    rfl

noncomputable def cls (s0 s1 s2 s3 : Bool) : ℝ := ∑ a ∈ univ.filter Turns,
  ∑ p ∈ univ.filter (Sol (dz a.1) (dz a.2.1) (dz a.2.2.1) (dz a.2.2.2)), th s0 s1 s2 s3 a p

lemma cls_rot (s0 s1 s2 s3 : Bool) : cls s0 s1 s2 s3 = cls s1 s2 s3 s0 := by
  let r : ∀ α : Type, α × α × α × α ≃ α × α × α × α := fun α =>
    ⟨fun a => (a.2.1, a.2.2.1, a.2.2.2, a.1), fun a => (a.2.2.2, a.1, a.2.1, a.2.2.1), fun _ => rfl, fun _ => rfl⟩
  refine sum_equiv (r _) (fun a => ?_) fun a _ => sum_equiv (r _) (fun p => ?_) fun p _ => ?_
  · simp only [mem_filter, mem_univ, true_and, Turns, r, Equiv.coe_fn_mk]; tauto
  · simp only [mem_filter, mem_univ, true_and, Sol, r, Equiv.coe_fn_mk]
    exact and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · simp only [th, r, Equiv.coe_fn_mk]; ring

lemma cls_low (s : Bool) : cls true false s false ≤ 6422 ^ 2 * (if s then 6422 ^ 2 else 1) * tot s.toNat := by
  have hs : s.toNat < 2 := by cases s <;> decide
  have e : ∀ (a : Dirs) (p : Pos), th true false s false a p =
      6422 ^ 2 * (if s then 6422 ^ 2 else 1) * (gN s.toNat a.1 a.2.1 a.2.2.1 a.2.2.2 p : ℝ) := fun a p => by
    simp only [th, gN, fw_eq _ _ (cat_lt _) _ (cat_lt _) _ (Fin.is_lt _)]
    cases s <;> simp <;> ring
  simp only [cls, e, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← total hs, sum_comm (s := range 35) (f := fun b c => ∑ a ∈ range 35, ∑ d ∈ range 35, one _ a b c d)]
  have k := sum_dirs fun a b c d => (one s.toNat a b c d : ℝ)
  have k2 : ∑ a ∈ range 35, ∑ b ∈ range 35, ∑ c ∈ range 35, ∑ d ∈ range 35, (one s.toNat a b c d : ℝ) =
      ∑ c ∈ range 35, ∑ b ∈ range 35, ∑ a ∈ range 35, ∑ d ∈ range 35, (one s.toNat a b c d : ℝ) := by
    rw [sum_comm]
    simp only [sum_comm (s := range 35) (f := fun a c => ∑ d ∈ range 35, (one s.toNat a _ c d : ℝ))]
    exact sum_comm
  push_cast
  rw [← k2, ← k]
  refine (sum_le_sum fun a ha => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset Turns _) fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨n0, n1, n2, n3⟩ : Turns a := of_mem (mem_coe.2 ha)
  exact_mod_cast sol_one hs n0 n1 n2 n3

def Nt (s0 s1 s2 s3 : Bool) : ℤ :=
  if nlow s0 s1 s2 s3 = 1 then 6422 ^ 2 * tot 0 else if s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s3 then 6422 ^ 4 * tot 1 else nc s0 s1 s2 s3

theorem class_tight (s0 s1 s2 s3 : Bool) :
    ∑ t ∈ univ.filter (Closed PRO.lines), th s0 s1 s2 s3 (dirs dir t) t.2 ≤ 19321 * (Nt s0 s1 s2 s3 : ℝ) := by
  have h := sum_closed _ (th_nn s0 s1 s2 s3)
  have a0 : cls true false false false ≤ ((6422 ^ 2 * tot 0 : ℤ) : ℝ) := (cls_low false).trans_eq (by simp; norm_num)
  have a1 : cls true false true false ≤ ((6422 ^ 4 * tot 1 : ℤ) : ℝ) := (cls_low true).trans_eq (by simp; norm_num)
  unfold Nt
  split_ifs with h1 h2
  · refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (b := cls true false false false) ?_ a0) (by norm_num))
    show cls s0 s1 s2 s3 = _
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;>
      first | rfl | exact absurd h1 (by decide) | exact cls_rot _ _ _ _ | exact (cls_rot _ _ _ _).symm |
        exact (cls_rot _ _ _ _).trans (cls_rot _ _ _ _)
  · refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (b := cls true false true false) ?_ a1) (by norm_num))
    show cls s0 s1 s2 s3 = _
    cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> first | exact absurd h2 (by decide) | exact cls_rot _ _ _ _ | rfl
  · rw [← nc_eq]; exact class_le _ _ _ _

def cycT (c : Bool → Bool → Bool → Bool → ℚ) : ℚ :=
  19321 / 8 / 6422 ^ 8 * ∑ s0, ∑ s1, ∑ s2, ∑ s3, c s0 s1 s2 s3 * Nt s0 s1 s2 s3

theorem cycT_sum (Φ : Names.Sub (Fin PRO.H) 93 → ℝ) (hodd : ∀ S, (∃ a, Odd (S a).card) → Φ S = 0)
    (c : Bool → Bool → Bool → Bool → ℚ) (c0 : ∀ s0 s1 s2 s3, 0 ≤ c s0 s1 s2 s3)
    (h : ∀ t S, Reads PRO.lines t S → Φ S ≤ (c (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) : ℝ) * o8 t) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin PRO.H) 93 => EvenS PRO.lines S ∧ (inc S).card = 8), Φ S ≤ cycT c := by
  have c0' : ∀ s0 s1 s2 s3, (0 : ℝ) ≤ c s0 s1 s2 s3 := fun _ _ _ _ => by exact_mod_cast c0 _ _ _ _
  let f : Cyc (Fin PRO.H) 93 → Bool × Bool × Bool × Bool → ℝ := fun t s =>
    c s.1 s.2.1 s.2.2.1 s.2.2.2 / 6422 ^ 8 * th s.1 s.2.1 s.2.2.1 s.2.2.2 (dirs dir t) t.2
  have f0 : ∀ t s, 0 ≤ f t s := fun t s => mul_nonneg (div_nonneg (c0' _ _ _ _) (by positivity)) (th_nn _ _ _ _ _ _)
  have h1 := sum_cycles (geo8 PRO_good) Φ (fun t => ∑ s, f t s) (fun t => sum_nonneg fun s _ => f0 t s) hodd
    fun t S hr => (h t S hr).trans ((mul_le_mul_of_nonneg_left (o8_le t) (c0' _ _ _ _)).trans
      (le_trans (le_of_eq (by simp only [f]; ring)) (single_le_sum (fun s _ => f0 t s)
        (mem_univ (cs t.2.1, cs t.2.2.1, cs t.2.2.2.1, cs t.2.2.2.2)))))
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum fun s _ => (mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left (class_tight s.1 s.2.1 s.2.2.1 s.2.2.2) (div_nonneg (c0' _ _ _ _) (by positivity))))
  have e : ((cycT c : ℚ) : ℝ) * 8 = ∑ s : Bool × Bool × Bool × Bool,
      (c s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ) / 6422 ^ 8 * (19321 * (Nt s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ)) := by
    simp only [cycT, Fintype.sum_prod_type, mul_sum]
    push_cast
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith

end MoulinTracked.Proof.Lines35.Tight
