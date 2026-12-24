import Rejected.Basic
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Boxes
variable {q : ℕ} [NeZero q]

def ind (s : Finset (ZMod q)) : ZMod q → ℂ := fun x => if x ∈ s then 1 else 0

theorem mem_ival {lo hi : ℤ} {x : ZMod q} : x ∈ ival q lo hi ↔ ∃ t : ℤ, lo ≤ t ∧ t ≤ hi ∧ (t : ZMod q) = x := by
  unfold ival
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩

theorem tv_ind {s : Finset (ZMod q)} (hs : IsIval s) : tv (ind s) ≤ 2 := by
  obtain ⟨lo, hi, rfl⟩ := hs
  have key : ∀ x : ZMod q, ‖ind (ival q lo hi) (x + 1) - ind (ival q lo hi) x‖
      ≤ (if x = ((lo - 1 : ℤ) : ZMod q) then (1 : ℝ) else 0) + (if x = ((hi : ℤ) : ZMod q) then (1 : ℝ) else 0) := by
    intro x
    have p1 : (0 : ℝ) ≤ (if x = ((lo - 1 : ℤ) : ZMod q) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have p2 : (0 : ℝ) ≤ (if x = ((hi : ℤ) : ZMod q) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    unfold ind
    by_cases h1 : x + 1 ∈ ival q lo hi <;> by_cases h2 : x ∈ ival q lo hi
    · rw [if_pos h1, if_pos h2, sub_self, norm_zero]; linarith
    · rw [if_pos h1, if_neg h2, sub_zero, norm_one]
      obtain ⟨t, a, b, c⟩ := mem_ival.1 h1
      have hx : x = ((t - 1 : ℤ) : ZMod q) := by push_cast; rw [c]; ring
      have : t = lo := by
        by_contra hne
        exact h2 (mem_ival.2 ⟨t - 1, by omega, by omega, hx.symm⟩)
      subst this
      rw [if_pos hx]; linarith
    · rw [if_neg h1, if_pos h2, zero_sub, norm_neg, norm_one]
      obtain ⟨t, a, b, c⟩ := mem_ival.1 h2
      have : t = hi := by
        by_contra hne
        exact h1 (mem_ival.2 ⟨t + 1, by omega, by omega, by push_cast; rw [c]⟩)
      subst this
      rw [if_pos c.symm]; linarith
    · rw [if_neg h1, if_neg h2, sub_self, norm_zero]; linarith
  unfold tv
  refine le_trans (sum_le_sum fun x _ => key x) ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, if_true]; norm_num

theorem tv_sub (f g : ZMod q → ℂ) : tv (fun x => f x - g x) ≤ tv f + tv g := by
  unfold tv
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have : f (x + 1) - g (x + 1) - (f x - g x) = (f (x + 1) - f x) - (g (x + 1) - g x) := by ring
  rw [this]; exact norm_sub_le _ _

theorem ind_sdiff {C R : Finset (ZMod q)} (h : R ⊆ C) : ind (C \ R) = fun x => ind C x - ind R x := by
  funext x
  unfold ind
  by_cases h1 : x ∈ R
  · have := h h1
    simp [h1, this]
  · by_cases h2 : x ∈ C <;> simp [h1, h2]

def part (C R : Finset (ZMod q)) (b : Bool) : Finset (ZMod q) := if b then C \ R else R
def fam (C R : Finset (ZMod q)) (b : Bool) : ZMod q → ℂ := ind (part C R b)

theorem part_subset {C R : Finset (ZMod q)} (h : R ⊆ C) (b : Bool) : part C R b ⊆ C := by
  cases b
  · exact h
  · exact sdiff_subset

theorem mem_part {C R : Finset (ZMod q)} (h : R ⊆ C) (b : Bool) (x : ZMod q) :
    x ∈ part C R b ↔ x ∈ C ∧ b = decide (x ∉ R) := by
  cases b
  · simp only [part, Bool.false_eq_true, if_false]
    constructor
    · intro hx; exact ⟨h hx, by simp [hx]⟩
    · rintro ⟨_, hx⟩; simpa using hx
  · simp only [part, if_true, mem_sdiff]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by simp [b]⟩
    · rintro ⟨a, hx⟩; exact ⟨a, by simpa using hx⟩

theorem card_part {C R : Finset (ZMod q)} (h : R ⊆ C) (b : Bool) :
    ((part C R b).card : ℝ) = if b then (C.card : ℝ) - R.card else R.card := by
  cases b
  · simp [part]
  · have := card_sdiff_add_card_eq_card h
    have h2 : ((C \ R).card : ℝ) + R.card = C.card := by exact_mod_cast this
    simp only [part, if_true]; linarith

theorem tv_fam {C R : Finset (ZMod q)} (hC : IsIval C) (hR : IsIval R) (h : R ⊆ C) :
    ∑ b, tv (fam C R b) ≤ 6 := by
  rw [Fintype.sum_bool]
  have h1 : fam C R true = fun x => ind C x - ind R x := ind_sdiff h
  have h2 : fam C R false = ind R := rfl
  rw [h1, h2]
  have := tv_sub (ind C) (ind R)
  have := tv_ind hC
  have := tv_ind hR
  linarith

theorem fam_zero {C R : Finset (ZMod q)} (h : R ⊆ C) (b : Bool) (x : ZMod q) (hx : x ∉ C) : fam C R b x = 0 := by
  unfold fam ind
  exact if_neg fun h' => hx (part_subset h b h')

theorem tv_fam_le {C R : Finset (ZMod q)} (hC : IsIval C) (hR : IsIval R) (h : R ⊆ C) {a : ℝ} (ha : 0 < a)
    (hl : C.Nonempty → 3 * a ≤ C.card) : ∑ b, tv (fam C R b) ≤ 2 * C.card / a := by
  by_cases hn : C.Nonempty
  · refine le_trans (tv_fam hC hR h) ?_
    rw [le_div_iff₀ ha]; have := hl hn; linarith
  · have hz : ∀ b x, fam C R b x = 0 := fun b x => fam_zero h b x fun hx => hn ⟨x, hx⟩
    have : ∑ b, tv (fam C R b) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      unfold tv
      refine sum_eq_zero fun x _ => ?_
      rw [hz, hz, sub_self, norm_zero]
    rw [this]; positivity

theorem norm_fam_sum {C R : Finset (ZMod q)} (h : R ⊆ C) (x : ZMod q) :
    ∑ b, ‖fam C R b x‖ = if x ∈ C then 1 else 0 := by
  rw [Fintype.sum_bool]
  unfold fam ind part
  by_cases h1 : x ∈ R
  · have := h h1
    simp [h1, this]
  · by_cases h2 : x ∈ C <;> simp [h1, h2]

theorem norm_fam_sum2 {C R : Finset (ZMod q)} (h : R ⊆ C) :
    ∑ b, ∑ x, ‖fam C R b x‖ ≤ C.card := by
  rw [sum_comm, sum_congr rfl fun x _ => norm_fam_sum h x]
  simp

theorem sum_ind {s t : Finset (ZMod q)} (h : s ⊆ t) : ∑ x ∈ t, ind s x = s.card := by
  unfold ind
  rw [← sum_filter]
  have : t.filter (fun x => x ∈ s) = s := by
    ext x; simp only [mem_filter]; exact ⟨fun a => a.2, fun a => ⟨h a, a⟩⟩
  rw [this]; simp

theorem prod_ind {I : Type} [Fintype I] (s : I → Finset (ZMod q)) (y : I → ZMod q) :
    ∏ i, ind (s i) (y i) = if ∀ i, y i ∈ s i then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i _ => if_pos (h i)
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem mean_pi {I : Type} [Fintype I] (S : I → Finset (ZMod q)) (f : I → ZMod q → ℂ) :
    mean (Fintype.piFinset S) (fun y => ∏ i, f i (y i)) = ∏ i, ((∑ x ∈ S i, f i x) / (S i).card) := by
  unfold mean
  rw [prod_div_distrib, prod_univ_sum, Fintype.card_piFinset]
  push_cast; rfl

theorem mean_ite {α : Type} (s : Finset α) (f : α → ℂ) (p : α → Prop)
    (h : ∀ x ∈ s, f x = if p x then 1 else 0) : mean s f = (prob s p : ℝ) := by
  unfold mean prob
  rw [sum_congr rfl h, ← sum_filter]
  simp

end Boxes

end
end Rejected
