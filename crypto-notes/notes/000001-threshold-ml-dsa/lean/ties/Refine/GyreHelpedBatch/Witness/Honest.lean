import Refine.GyreHelpedBatch.Main.Honest
/-! # An honest batch of one group passes under some oracles -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Rust Classical Common Refine.GyreHelped _root_.GyreHelped.Engine

/-- Under oracles whose streams give 1, no coin is a node, so at each shape all helpers of a batch of one group pass. -/
theorem honest_met (g : Geometry) (hg : Valid g) (A : Mat) : ∃ (O : Oracles) (z : Sizes) (n : ℕ),
    (z.randoms = 1 * Circuit.size g.κ ∧ z.covers = 1 * Circuit.shows g.κ) ∧ ∀ a,
    (((together O fun a => ⟨a, fun _ => [], [], [], [], z, Circuit.groups (At g.κ (helperPt a)) 1 A⟩)^[n]
      (fun _ => .new g, fun _ => [])).1 a).stage = .passed := by
  have hκ : g.κ ≤ 33 := by obtain ⟨⟨_, a, b, _⟩, _⟩ := hg; unfold Geometry.D₀ at b; omega
  have h1 : Circuit.size g.κ ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  have h2 : Circuit.shows g.κ ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
  obtain ⟨z, z1, z2⟩ : ∃ z : Sizes, z.randoms = 1 * Circuit.size g.κ ∧ z.covers = 1 * Circuit.shows g.κ := by
    refine ⟨⟨Circuit.size g.κ, 0, Circuit.shows g.κ⟩, ?_, ?_⟩ <;> simp [Sizes.randoms, Sizes.covers]
  obtain ⟨n, h | ⟨a, y, t, k, -, -, j, -, e⟩⟩ := honestPasses ⟨0, 0, 1⟩ g hg (fun _ _ => []) [] [] (fun _ => []) z 1 A (fun _ _ => rfl) z1 z2
    (by omega) (by rw [z2, one_mul]; exact (Nat.mul_le_mul h2 (show _ ≤ 782 by omega)).trans (by norm_num))
  · exact ⟨_, z, n, ⟨z1, z2⟩, h⟩
  · have := congrFun e 1
    cases t <;> exact absurd this (by simp [Helper.coin, Ext.of])
/-- Two groups meet the bounds of the claim at each shape. -/
theorem two_fit (g : Geometry) (hg : Valid g) : 2 * Circuit.size g.κ + 2 * Circuit.shows g.κ ≤ 2 ^ 24 ∧ 2 * Circuit.shows g.κ * (23 * g.κ + 23) ≤ 2 ^ 28 := by
  have hκ : g.κ ≤ 33 := by obtain ⟨⟨_, a, b, _⟩, _⟩ := hg; unfold Geometry.D₀ at b; omega
  rw [Circuit.size_eq, Circuit.shows_eq]
  split_ifs <;> omega
/-- Three groups do not at 32 lanes, nor 49 at one lane, nor 18 at four. -/
theorem three_not : Valid ⟨128, 32, 32⟩ ∧ ¬ 3 * Circuit.shows 32 * (23 * 32 + 23) ≤ 2 ^ 28 ∧ ¬ 49 * Circuit.shows 1 * (23 * 1 + 23) ≤ 2 ^ 28 ∧
    ¬ 18 * Circuit.shows 4 * (23 * 4 + 23) ≤ 2 ^ 28 := by
  refine ⟨by simp [Valid, Geometry.Ok, Geometry.D₀], ?_, ?_, ?_⟩ <;> rw [Circuit.shows_eq] <;> norm_num
end Refine.GyreHelpedBatch.Witness
