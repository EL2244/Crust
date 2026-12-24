import MoulinTracked.Proof.Lines18.SharpTab
import MoulinTracked.Proof.Lines18.TightC0
import MoulinTracked.Proof.Lines18.TightC1
import MoulinTracked.Proof.Lines18.TightC2
import MoulinTracked.Proof.Lines18.TightC3
import MoulinTracked.Proof.Lines18.TightC4
import MoulinTracked.Proof.Lines18.TightC5
import MoulinTracked.Proof.Lines18.TightC6
import MoulinTracked.Proof.Lines18.TightC7
import MoulinTracked.Proof.Lines18.TightCnt
open MoulinTracked.Proof.Signs.Names

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 4000

namespace MoulinTracked.Proof.Lines18.Tight

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs.Names MoulinTracked.Proof.Signs.Names.Tab MoulinTracked.Proof.Lines18.Sharp

def tot (s : ℕ) : ℕ := if s = 0 then 1763266193228587060 else 22029797510812

lemma cnt_eq (s lo n lo' m : ℕ) : cnt s lo n lo' m = ∑ b ∈ Ico lo (lo + n), ∑ c ∈ Ico lo' (lo' + m),
    ∑ a ∈ range 18, ∑ d ∈ range 18, one s a b c d := by
  rw [cnt]
  simp only [force_eq, sumTo_eq, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_eq]

lemma total {s : ℕ} (hs : s < 2) : ∑ b ∈ range 18, ∑ c ∈ range 18, ∑ a ∈ range 18, ∑ d ∈ range 18, one s a b c d = tot s := by
  have sp : ∀ f : ℕ → ℕ, ∑ i ∈ range 18, f i = ∑ i ∈ Ico 0 (0 + 11), f i + ∑ i ∈ Ico 11 (11 + 1), f i +
      ∑ i ∈ Ico 12 (12 + 6), f i := fun f => by
    rw [sum_Ico_consecutive f (by norm_num) (by norm_num), sum_Ico_consecutive f (by norm_num) (by norm_num), range_eq_Ico]
  rw [sp]
  simp only [sp fun c => ∑ a ∈ range 18, ∑ d ∈ range 18, one s a _ c d, sum_add_distrib, ← cnt_eq]
  have h_0_0 := c_0_0
  have h_0_12 := c_0_12
  have h_12_0 := c_12_0
  have h_12_12 := c_12_12
  have h_0_11 := c_0_11
  have h_11_0 := c_11_0
  have h_11_11 := c_11_11
  have h_11_12 := c_11_12
  have h_12_11 := c_12_11
  simp only [Bool.and_eq_true, Nat.beq_eq] at h_0_0 h_0_12 h_12_0 h_12_12 h_0_11 h_11_0 h_11_11 h_11_12 h_12_11
  interval_cases s
  · rw [h_0_0.1, h_0_12.1, h_12_0.1, h_12_12.1, h_0_11.1, h_11_0.1, h_11_11.1, h_11_12.1, h_12_11.1]
    rfl
  · rw [h_0_0.2, h_0_12.2, h_12_0.2, h_12_12.2, h_0_11.2, h_11_0.2, h_11_11.2, h_11_12.2, h_12_11.2]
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

lemma cls_low (s : Bool) : cls true false s false ≤ 7102 ^ 2 * (if s then 7102 ^ 2 else 1) * tot s.toNat := by
  have hs : s.toNat < 2 := by cases s <;> decide
  have e : ∀ (a : Dirs) (p : Pos), th true false s false a p =
      7102 ^ 2 * (if s then 7102 ^ 2 else 1) * (gN s.toNat a.1 a.2.1 a.2.2.1 a.2.2.2 p : ℝ) := fun a p => by
    simp only [th, gN, fw_eq _ _ (cat_lt _) _ (cat_lt _) _ (Fin.is_lt _)]
    cases s <;> simp <;> ring
  simp only [cls, e, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← total hs, sum_comm (s := range 18) (f := fun b c => ∑ a ∈ range 18, ∑ d ∈ range 18, one _ a b c d)]
  have k := sum_dirs fun a b c d => (one s.toNat a b c d : ℝ)
  have k2 : ∑ a ∈ range 18, ∑ b ∈ range 18, ∑ c ∈ range 18, ∑ d ∈ range 18, (one s.toNat a b c d : ℝ) =
      ∑ c ∈ range 18, ∑ b ∈ range 18, ∑ a ∈ range 18, ∑ d ∈ range 18, (one s.toNat a b c d : ℝ) := by
    rw [sum_comm]
    simp only [sum_comm (s := range 18) (f := fun a c => ∑ d ∈ range 18, (one s.toNat a _ c d : ℝ))]
    exact sum_comm
  push_cast
  rw [← k2, ← k]
  refine (sum_le_sum fun a ha => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset Turns _) fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨n0, n1, n2, n3⟩ : Turns a := of_mem (mem_coe.2 ha)
  exact_mod_cast sol_one hs n0 n1 n2 n3

def Nt (s0 s1 s2 s3 : Bool) : ℤ :=
  if nlow s0 s1 s2 s3 = 1 then 7102 ^ 2 * tot 0 else if s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s3 then 7102 ^ 4 * tot 1 else nc s0 s1 s2 s3

theorem class_tight (s0 s1 s2 s3 : Bool) :
    ∑ t ∈ univ.filter (Closed BIG.lines), th s0 s1 s2 s3 (dirs dir t) t.2 ≤ 37249 * (Nt s0 s1 s2 s3 : ℝ) := by
  have h := sum_closed _ (th_nn s0 s1 s2 s3)
  have a0 : cls true false false false ≤ ((7102 ^ 2 * tot 0 : ℤ) : ℝ) := (cls_low false).trans_eq (by simp; norm_num)
  have a1 : cls true false true false ≤ ((7102 ^ 4 * tot 1 : ℤ) : ℝ) := (cls_low true).trans_eq (by simp; norm_num)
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
  37249 / 8 / 7102 ^ 8 * ∑ s0, ∑ s1, ∑ s2, ∑ s3, c s0 s1 s2 s3 * Nt s0 s1 s2 s3

theorem cycT_sum (Φ : Names.Sub (Fin BIG.H) 97 → ℝ) (hodd : ∀ S, (∃ a, Odd (S a).card) → Φ S = 0)
    (c : Bool → Bool → Bool → Bool → ℚ) (c0 : ∀ s0 s1 s2 s3, 0 ≤ c s0 s1 s2 s3)
    (h : ∀ t S, Reads BIG.lines t S → Φ S ≤ (c (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) : ℝ) * o8 t) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin BIG.H) 97 => EvenS BIG.lines S ∧ (inc S).card = 8), Φ S ≤ cycT c := by
  have c0' : ∀ s0 s1 s2 s3, (0 : ℝ) ≤ c s0 s1 s2 s3 := fun _ _ _ _ => by exact_mod_cast c0 _ _ _ _
  let f : Cyc (Fin BIG.H) 97 → Bool × Bool × Bool × Bool → ℝ := fun t s =>
    c s.1 s.2.1 s.2.2.1 s.2.2.2 / 7102 ^ 8 * th s.1 s.2.1 s.2.2.1 s.2.2.2 (dirs dir t) t.2
  have f0 : ∀ t s, 0 ≤ f t s := fun t s => mul_nonneg (div_nonneg (c0' _ _ _ _) (by positivity)) (th_nn _ _ _ _ _ _)
  have h1 := sum_cycles (geo8 BIG_good) Φ (fun t => ∑ s, f t s) (fun t => sum_nonneg fun s _ => f0 t s) hodd
    fun t S hr => (h t S hr).trans ((mul_le_mul_of_nonneg_left (o8_le t) (c0' _ _ _ _)).trans
      (le_trans (le_of_eq (by simp only [f]; ring)) (single_le_sum (fun s _ => f0 t s)
        (mem_univ (cs t.2.1, cs t.2.2.1, cs t.2.2.2.1, cs t.2.2.2.2)))))
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum fun s _ => (mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left (class_tight s.1 s.2.1 s.2.2.1 s.2.2.2) (div_nonneg (c0' _ _ _ _) (by positivity))))
  have e : ((cycT c : ℚ) : ℝ) * 8 = ∑ s : Bool × Bool × Bool × Bool,
      (c s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ) / 7102 ^ 8 * (37249 * (Nt s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ)) := by
    simp only [cycT, Fintype.sum_prod_type, mul_sum]
    push_cast
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith

end MoulinTracked.Proof.Lines18.Tight
