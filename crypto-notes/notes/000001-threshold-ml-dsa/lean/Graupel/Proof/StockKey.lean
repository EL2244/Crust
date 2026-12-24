import Common.Laws
import Common.MLDSA
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common Common.Stock
noncomputable section
namespace Graupel.Proof.Sign

theorem mem_boxInt {n : ℕ} {v : Vec n ℤ} : v ∈ (boxInt n (-4) 8).support ↔ ∀ i, |v i| ≤ 4 := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨u, -, rfl⟩ i
    have := (u i).isLt
    show |-4 + ((u i).val : ℤ)| ≤ 4
    rw [abs_le]; omega
  · intro h
    refine ⟨fun i => ⟨(v i + 4).toNat, by have := abs_le.1 (h i); omega⟩, PMF.mem_support_uniformOfFintype _, funext fun i => ?_⟩
    have := abs_le.1 (h i)
    show -4 + (((v i + 4).toNat : ℕ) : ℤ) = v i
    omega
theorem mem_stockKey {s : Pair} : s ∈ key.support ↔ (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4 := by
  rw [← mem_boxInt, ← mem_boxInt]
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 h
    exact ⟨ha, hb⟩
  · exact fun h => (PMF.mem_support_bind_iff ..).2 ⟨_, h.1, (PMF.mem_support_bind_iff ..).2 ⟨_, h.2, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem zero_mem : key 0 ≠ 0 := mem_stockKey.2 ⟨fun _ => by simp, fun _ => by simp⟩
end Graupel.Proof.Sign
