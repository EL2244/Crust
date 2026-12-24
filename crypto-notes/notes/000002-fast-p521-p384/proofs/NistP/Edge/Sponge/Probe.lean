import NistP.Edge.Text.Shake
import NistP.Edge.Tactic
/-! # shake256_probe touches pages and leaves the memory as it was -/
namespace NistP.Edge.Shake
variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat} {m : Mem}

open Text.shake in
/-- The functions that are the same with and without optimisation. -/
def common : Program := ⟨[("shake256_probe", shake256_probe), ("shake256_load", shake256_load), ("shake256_blocks", shake256_blocks),
  ("shake256_absorb", shake256_absorb), ("shake256_finish", shake256_finish), ("shake256_squeeze", shake256_squeeze), ("shake256_copy", shake256_copy)], data⟩

/-- The readings with and without optimisation. -/
def readings : List Program := [Text.shake, Text.shakeSlow]

theorem has_common {S : Program} (hS : S ∈ readings) (hP : P.Has S ρ γ) : P.Has common ρ γ := by
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;> exact hP.part (.of_check (by decide +kernel))

def pushes (m : Mem) : Nat → Mem
  | 0 => m
  | i + 1 => (pushes m i).push ⟨(List.replicate 1008 Cell.unset).toArray, true, 16, none⟩

theorem size_pushes (m : Mem) : ∀ i, (pushes m i).size = m.size + i
  | 0 => rfl
  | i + 1 => by rw [pushes, Array.size_push, size_pushes m i]; rfl

theorem shrink_pushes (m : Mem) : ∀ i, Array.shrink (pushes m i) m.size = m
  | 0 => Mem.shrink_size m
  | i + 1 => by rw [pushes, Mem.shrink_push _ _ _ (by rw [size_pushes]; omega), shrink_pushes m i]

def prober : Program := ⟨[("shake256_probe", Text.shake.shake256_probe)], []⟩

theorem probe (hP : P.Has prober ρ γ) (k : Nat) (hk : k ≤ 64) : Ran P X (ρ "shake256_probe") [.int k] m .unset m := by
  edge_enter hP
  edge
  edge_loop (fun i : Nat => [(1, .int i), (2, .int 1008)]) (fun i : Nat => pushes m i) (fun i => i ≤ k) (fun i => k - i)
  · edge_again 0
    rfl
  edge_turn i hi
  edge [size_pushes]
  edge_split h
  · edge [size_pushes]
    edge_again (i + 1)
    rfl
  · edge [size_pushes]
    refine Eqn.intro (shrink_pushes m i) ?_
    edge

end NistP.Edge.Shake
