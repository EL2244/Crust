import RobustTools.Statement.BlameHonest
import RobustTools.Proof.Blame
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.Slots
/-! Honest claims after a check that fails. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common
open SeedEngine (Points Slots Triple Nodes signed lag inner)
open SeedEngine.Proof

theorem honestLevel : HonestLevel := fun σ Λ _ _ ν s₀ b B c L g z h h1 h8 => by
  refine ⟨?_, ?_⟩
  · rw [sum_comm]
    exact sum_congr rfl fun s _ => by rw [← mul_sum, Check.sum_part_nodes h (by omega)]
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [show inner B ((c.next ν b B s₀ g z).X s) ((c.next ν b B s₀ g z).Y s) = c.part ν b B z s from rfl,
      Check.part_interpolate h h1 h8 B c z s, mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm ..

theorem honestPads : HonestPads := by
  refine ⟨fun H A _ _ C S m t pad a b h => ?_, fun H R σ _ _ π T C M family m t w s hF a b h => ?_⟩
  · rcases padsName H A S m t pad h with ⟨j, hj, k⟩ | ⟨j, hj, l, hl, k⟩
    · exact .inl ⟨j, mem_inter.2 ⟨hj, by_contra fun c => k (a j (mem_sdiff.2 ⟨hj, c⟩))⟩, k⟩
    · by_cases c : j ∈ C
      · exact .inr ⟨j, mem_inter.2 ⟨hj, c⟩, l, hl, k⟩
      · exact .inr ⟨l, mem_inter.2 ⟨hl, by_contra fun c' => k (b j (mem_sdiff.2 ⟨hj, c⟩) l (mem_sdiff.2 ⟨hl, c'⟩))⟩, j, hj, k.symm⟩
  · rcases coversName H R σ π T M family m t w s hF h with ⟨j, hj, k⟩ | ⟨B, hB, j, hj, l, hl, k⟩
    · exact .inl ⟨j, mem_inter.2 ⟨hj, by_contra fun c => k (a j (mem_sdiff.2 ⟨hj, c⟩))⟩, k⟩
    · by_cases c : j ∈ C
      · exact .inr ⟨B, hB, j, mem_inter.2 ⟨hj, c⟩, l, hl, k⟩
      · exact .inr ⟨B, hB, l, mem_inter.2 ⟨hl, by_contra fun c' => k (b B hB j (mem_sdiff.2 ⟨hj, c⟩) l (mem_sdiff.2 ⟨hl, c'⟩))⟩, j, hj, k.symm⟩

theorem bundleParts : BundleParts := fun H R σ I _ _ _ π T f M slot y y' τ s hM hy h => by
  by_contra c
  push Not at c
  refine h ?_
  have k := packed H R σ π T f M ∅ 0 (fun a j => ∑ p with slot p = a, y p j) (fun a => ∑ p with slot p = a, τ p) hM (by simp) fun a =>
    Points.Shares.sum _ fun p hp => (mem_filter.1 hp).2 ▸ hy p
  rw [← congrFun k s]
  exact congrFun (Cover.decode_congr T fun j hj => by simp [Slots.cover, c _ j hj]) s

end RobustTools.Proof
