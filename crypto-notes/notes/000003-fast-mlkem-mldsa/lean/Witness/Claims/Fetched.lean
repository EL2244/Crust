import Challenge
/-! # What the claims on machine code give together with the claims on the text -/
namespace PQ.Bytes.Controls
open Isa Top

theorem every_file (h : Challenge.executes) : (∀ p ∈ x86Files ++ a64Files, ∃ O, (p, O) ∈ objects ∧ Executes (p, O) ∧ Barriers (p, O)) ∧ objects.map (·.1) = x86Files ++ a64Files :=
  ⟨fun p k => by
    obtain ⟨x, a, rfl⟩ := List.mem_map.1 (h.1 ▸ k)
    exact ⟨x.2, a, h.2 x a⟩, h.1⟩

/-- The results and classes under which the C of a target meets its contracts are those of runs on the bytes. -/
theorem every_target (h : Challenge.fetched) : ∀ asm ∈ [avx2Asm, avx512yAsm, avx512Asm, zenAsm, neonAsm, sha3Asm, v2Asm, appleAsm], ∀ a64 text api,
    Build.Joined ⟨a64, asm, text⟩ api → ∃ E κ, Build.Fetched ⟨a64, asm, text⟩ objects E κ ∧
      ∀ X : NistP.Edge.Outside, (∀ f args m, (∃ r, E f args m r) → ∃ r, E f args m r ∧ X f args m = some r) →
        ∀ f μ, api f μ → ∀ g, Like μ.sig g → Calm text X κ f { μ with sig := g } := fun asm k _ _ _ ⟨_, E, κ, r, _, _, _, s⟩ =>
  ⟨E, κ, h _ E κ (by revert asm; simp [x86Files, a64Files, avx2Asm, avx512yAsm, avx512Asm, zenAsm, neonAsm, sha3Asm, v2Asm, appleAsm]) r, s⟩

theorem both_edges (h : Challenge.edges) : Edge.LeafFetched (Code.edge_x86, Image.edge_x86.object Code.edge_x86) ∧
    Edge.LeafFetched (Code.edge_a64, Image.edge_a64.object Code.edge_a64) := ⟨h _ (by simp [objects]), h _ (by simp [objects])⟩

end PQ.Bytes.Controls
