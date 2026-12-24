import Rejected.Boxes
import Rejected.Fips
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Cells
open Fips

theorem mem_ival {lo hi : ℤ} {x : Zq} : x ∈ ival q lo hi ↔ ∃ t, lo ≤ t ∧ t ≤ hi ∧ x = (t : Zq) := by
  unfold ival
  rw [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [mem_Icc] at ht; exact ⟨t, ht.1, ht.2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, mem_Icc.2 ⟨h1, h2⟩, rfl⟩

theorem mem_cell {γ2 : ℕ} {h r : Zq} : r ∈ cell γ2 h ↔ highBits γ2 r = h := by
  unfold cell; rw [mem_filter]; exact and_iff_right (mem_univ _)

theorem size_bounds {u : Zq} {β : ℤ} (hu : size u ≤ β) : -β ≤ u.valMinAbs ∧ u.valMinAbs ≤ β := abs_le.1 hu

/-- The pass set of a coefficient of y. -/
def passZ (γ1 β : ℤ) (u : Zq) : Finset Zq :=
  ival q (-(γ1 - β) + 1 - u.valMinAbs) (γ1 - β - 1 - u.valMinAbs)

theorem passZ_sub {γ1 β : ℤ} {u : Zq} (hu : size u ≤ β) : passZ γ1 β u ⊆ ival q (-γ1 + 1) γ1 := by
  intro x hx
  obtain ⟨a, b⟩ := size_bounds hu
  obtain ⟨t, h1, h2, rfl⟩ := mem_ival.1 hx
  exact mem_ival.2 ⟨t, by omega, by omega, rfl⟩

theorem mem_passZ {γ1 β : ℤ} {u y : Zq} : y ∈ passZ γ1 β u ↔ size (y + u) < γ1 - β := by
  constructor
  · intro hx
    obtain ⟨t, h1, h2, rfl⟩ := mem_ival.1 hx
    have := size_le (x := (t : Zq) + u) (y := t + u.valMinAbs) (by rw [Int.cast_add, ZMod.coe_valMinAbs])
    exact this.trans_lt (abs_lt.2 ⟨by omega, by omega⟩)
  · intro h
    obtain ⟨a, b⟩ := abs_lt.1 h
    refine mem_ival.2 ⟨(y + u).valMinAbs - u.valMinAbs, by omega, by omega, ?_⟩
    rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, add_sub_cancel_right]

theorem card_passZ {γ1 β : ℤ} (u : Zq) (h0 : 0 ≤ β) (h1 : β < γ1) (h2 : γ1 ≤ 524288) :
    ((passZ γ1 β u).card : ℤ) = 2 * (γ1 - β) - 1 := by
  unfold passZ
  rw [card_ival (by rw [hq]; omega)]
  omega

variable {γ2 : ℕ} (hγ : γ2 = (q - 1) / 88 ∨ γ2 = (q - 1) / 32)
include hγ

theorem high_stable {β : ℤ} {r u : Zq} (hr : |lowBits γ2 r| < γ2 - β) (hu : size u ≤ β) :
    highBits γ2 (r + u) = highBits γ2 r := by
  obtain ⟨n, lo, hlo, h1, h2⟩ := decomp_spec hγ (highBits γ2 r)
  obtain ⟨t, ht, e⟩ := (h1 r).1 rfl
  have e2 := h2 t ht
  rw [← e] at e2
  rw [e2] at hr
  obtain ⟨a, b⟩ := size_bounds hu
  obtain ⟨c, d⟩ := abs_lt.1 hr
  rw [mem_Icc] at ht
  refine (h1 _).2 ⟨t + u.valMinAbs, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [← add_assoc, Int.cast_add _ u.valMinAbs, ZMod.coe_valMinAbs, ← e]

omit hγ in
/-- The pass set of a coefficient of w. -/
def passR (γ2 : ℕ) (β : ℤ) (h u : Zq) : Finset Zq :=
  (cell γ2 h).filter fun x => |lowBits γ2 (x - u)| < γ2 - β

theorem cell_spec (h : Zq) : IsIval (cell γ2 h) ∧ ((cell γ2 h).Nonempty → 2 * γ2 ≤ (cell γ2 h).card) := by
  obtain ⟨n, lo, hlo, h1, h2⟩ := decomp_spec hγ h
  obtain ⟨D, hD⟩ := gD hγ
  have e : cell γ2 h = ival q (2 * γ2 * n + lo) (2 * γ2 * n + γ2) := by
    ext x
    rw [mem_cell, h1, mem_ival]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_Icc] at ht
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨t, a, b, rfl⟩
      exact ⟨t - 2 * γ2 * n, mem_Icc.2 ⟨by omega, by omega⟩, by rw [add_sub_cancel]⟩
  refine ⟨⟨_, _, e⟩, ?_⟩
  rintro ⟨x, hx⟩
  rw [e] at hx ⊢
  obtain ⟨t, a, b, -⟩ := mem_ival.1 hx
  rw [card_ival (by rw [hq]; omega)]
  omega

theorem passR_spec {β : ℤ} (h0 : 0 ≤ β) (h1' : β < γ2) (h : Zq) : ∃ m : ℕ, ∀ u : Zq, size u ≤ β →
    IsIval (passR γ2 β h u) ∧ (passR γ2 β h u).card = m := by
  obtain ⟨n, lo, hlo, h1, h2⟩ := decomp_spec hγ h
  obtain ⟨D, hD⟩ := gD hγ
  by_cases hl : lo = γ2 + 1
  · refine ⟨0, fun u hu => ?_⟩
    have e : passR γ2 β h u = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨t, ht, -⟩ := (h1 x).1 (mem_cell.1 (mem_filter.1 hx).1)
      rw [mem_Icc] at ht; omega
    rw [e]
    exact ⟨⟨1, 0, by unfold ival; rw [Icc_eq_empty (by norm_num), image_empty]⟩, card_empty⟩
  · refine ⟨(2 * (γ2 - β) - 1 : ℤ).toNat, fun u hu => ?_⟩
    obtain ⟨a, b⟩ := size_bounds hu
    have e : passR γ2 β h u = ival q (2 * γ2 * n - (γ2 - β) + 1 + u.valMinAbs)
        (2 * γ2 * n + (γ2 - β) - 1 + u.valMinAbs) := by
      ext x
      unfold passR
      rw [mem_filter, mem_cell, mem_ival]
      constructor
      · rintro ⟨hx, hlow⟩
        have hs := high_stable hγ hlow hu
        rw [sub_add_cancel, hx] at hs
        obtain ⟨t, ht, e⟩ := (h1 _).1 hs.symm
        rw [e, h2 t ht] at hlow
        obtain ⟨c, d⟩ := abs_lt.1 hlow
        refine ⟨2 * γ2 * n + t + u.valMinAbs, by omega, by omega, ?_⟩
        rw [Int.cast_add _ u.valMinAbs, ZMod.coe_valMinAbs, ← e, sub_add_cancel]
      · rintro ⟨s, c, d, rfl⟩
        refine ⟨(h1 _).2 ⟨s - 2 * γ2 * n, mem_Icc.2 ⟨by omega, by omega⟩, by rw [add_sub_cancel]⟩, ?_⟩
        have e : ((s : Zq) - u) = ((2 * γ2 * n + (s - 2 * γ2 * n - u.valMinAbs) : ℤ) : Zq) := by
          rw [← add_sub_assoc, add_sub_cancel, Int.cast_sub, ZMod.coe_valMinAbs]
        rw [e, h2 _ (mem_Icc.2 ⟨by omega, by omega⟩)]
        exact abs_lt.2 ⟨by omega, by omega⟩
    refine ⟨⟨_, _, e⟩, ?_⟩
    rw [e, card_ival (by rw [hq]; omega)]
    congr 1
    omega
end Cells

end
end Rejected
