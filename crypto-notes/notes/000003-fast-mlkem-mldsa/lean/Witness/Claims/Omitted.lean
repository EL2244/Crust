import Witness.Claims.Edges
/-! # No instruction of the entry and exit code can be left out -/
namespace PQ.Edge.Claims
open Isa Code
open Isa.Core
open Isa.X86

/-- The places of the instructions from the label to the return, except for those that have no effect in the model or that others repeat. -/
def places (p : Program) (name : String) : List Nat :=
  (((text p name).zipIdx ((p.labels.lookup name).getD 0)).filter fun e =>
    !e.1 matches .s .nop | .s .lfence | .v .vzeroupper | .a .nop | .a (.barrier _)).map (·.2)

theorem counts : x86Names.map (places edge_x86 · |>.length) = [4, 28, 28, 52] ∧ a64Names.map (places edge_a64 · |>.length) = [2, 2, 45, 44] := by
  decide +kernel

theorem enter_x86 : ∀ i ∈ places edge_x86 "fastpq_edge_enter_x86", ¬EntersX86 (without edge_x86 false i) "fastpq_edge_enter_x86" :=
  fun i h => not_leaf [0x1f80] trivial (by revert i; decide +kernel)

theorem leave_sse2 : ∀ i ∈ places edge_x86 "fastpq_edge_leave_sse2", ¬LeavesX86 (without edge_x86 false i) "fastpq_edge_leave_sse2" clearedSse2 :=
  fun i h => not_leaf [0x1f80, 2 ^ 32 + 1] (by decide) (by revert i; decide +kernel)

theorem leave_avx2 : ∀ i ∈ places edge_x86 "fastpq_edge_leave_avx2", ¬LeavesX86 (without edge_x86 false i) "fastpq_edge_leave_avx2" clearedAvx2 :=
  fun i h => not_leaf [0x1f80, 2 ^ 32 + 1] (by decide) (by revert i; decide +kernel)

theorem leave_avx512 : ∀ i ∈ places edge_x86 "fastpq_edge_leave_avx512", ¬LeavesX86 (without edge_x86 false i) "fastpq_edge_leave_avx512" clearedAvx512 :=
  fun i h => not_leaf [0x1f80, 2 ^ 32 + 1] (by decide) (by revert i; decide +kernel)

/-- The code for SSE2 leaves the upper lanes, and the code for AVX2 the registers of AVX-512. -/
theorem narrower : ¬LeavesX86 edge_x86 "fastpq_edge_leave_sse2" clearedAvx2 ∧ ¬LeavesX86 edge_x86 "fastpq_edge_leave_avx2" clearedAvx512 :=
  ⟨not_leaf [0x1f80, 1] (by decide) (by decide +kernel), not_leaf [0x1f80, 1] (by decide) (by decide +kernel)⟩

theorem enter_a64 : ∀ n ∈ ["fastpq_edge_enter_dit", "fastpq_edge_enter_dit_sb"], ∀ i ∈ places edge_a64 n,
    ¬EntersA64 (without edge_a64 true i) n :=
  fun n hn i h => not_leaf [0] (by decide) (by revert n i; decide +kernel)

theorem leave_dit : ∀ i ∈ places edge_a64 "fastpq_edge_leave_dit", ¬LeavesDit (without edge_a64 true i) "fastpq_edge_leave_dit" :=
  fun i h => not_leaf [2 ^ 24, 2 ^ 32 + 1] trivial (by revert i; decide +kernel)

theorem leave_neon : ∀ i ∈ places edge_a64 "fastpq_edge_leave_neon", ¬LeavesNeon (without edge_a64 true i) "fastpq_edge_leave_neon" :=
  fun i h => not_leaf [2 ^ 32 + 1] trivial (by revert i; decide +kernel)

end PQ.Edge.Claims
