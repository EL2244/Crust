import Refine.RimeWider.Core.Statement
import Refine.RimeWider.Proof.Sums.Shares
/-! # The honest rests, split into the hidden sum and a known part -/
noncomputable section
namespace Refine.RampCore.Proof
open Classical Common
open Finset hiding image
open Refine.RimeWider (nine share rest)
open Refine.RimeWider.Sums (shares_sum portion_mul)
open Pingo.Ramp (int frac)

theorem splits : Splits := by
  intro φ ρ hρ hF S hS C U sub p ζ s others
  refine ⟨fun h => mem_Icc.2 ⟨?_, (card_le_card sdiff_subset).trans hS.1.le⟩, ?_⟩
  · have := le_card_sdiff C S; have := hS.1; omega
  have grid : ρ.grid = 10 := (by decide : ∀ ρ ∈ nine.take 5, ρ.grid = 10) ρ hρ
  have whole : ρ.D • int s + ρ.L • frac s = (ρ.L : ℤ) • s := by
    rw [RimeWider.Row.D, grid]
    have one (x : ℤ) : (2 ^ 10 * ρ.L) • (x / 1024) + ρ.L • (x % 1024) = (ρ.L : ℤ) • x := by
      simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; linear_combination (ρ.L : ℤ) * Int.mul_ediv_add_emod x 1024
    exact Prod.ext (funext fun j => one _) (funext fun j => one _)
  have key : ∑ i ∈ S \ C, share φ ρ p i S = (ρ.L : ℤ) • s + ∑ i ∈ S \ C, share φ ρ others i S := by
    rw [shares_sum, shares_sum, smul_sum, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    simp only [others]
    split_ifs with c
    · have : (ρ.holders φ)[m]! ∩ (S \ C) = (ρ.holders φ)[m]! ∩ S := by
        ext j
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k => disjoint_left.1 c h.1 (sub k)⟩⟩
      rw [this, portion_mul hF (List.mem_append_left _ (List.mem_of_mem_take hρ)) hS (mem_range.1 hm), smul_zero, add_zero]
    · rw [zero_add]
  simp only [rest, sum_sub_distrib]
  rw [← add_assoc, whole, key, add_sub_assoc]
end Refine.RampCore.Proof
