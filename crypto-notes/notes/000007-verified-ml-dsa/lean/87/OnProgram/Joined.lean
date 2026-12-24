import OnProgram.Refine
import OnProgram.Ship
/-! The printed text against the specification. -/
namespace MlDsa.OnProgram
open MlDsa.Signer Lang

/-- **The chain joins.** On the inputs of the game, the tree of the C text of an entry has the events of the
specification under the oracle Keccak. -/
theorem joined (O : Oracle) (e : Signer.Entry) (ins : List Bytes) (h : Fit e ins) (hl : ∀ b ∈ ins, b.length < 2 ^ 64) :
    Gives keccakOracle (Signer.Spec.exec e ins) (C.events O (entry e).link ins) := by
  have m : marks O (entry e).link ins = marks keccakOracle (entry e) ins :=
    (congrArg noLeak (linked O _ (entry_mem e) ins)).trans (noLeak_expand _)
  have mem : (entry e).link ∈ shipped := List.mem_map.2 ⟨_, entry_mem e, rfl⟩
  have w : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b := fun b hb => ⟨hl b hb, fit_bytes h b hb⟩
  have n : Ev.fault ∉ trace O (entry e).link ins := fun c =>
    no_fault keccakOracle h (m ▸ (List.mem_filter.2 ⟨c, rfl⟩ : Ev.fault ∈ marks O (entry e).link ins))
  rw [printed O _ mem _ w n, m]
  exact fine.refines _ e ins h
/-- The same for the verifier and Verify_internal. -/
theorem joined_verify (O : Oracle) (pk M σ : Bytes) (h : IsBytes pk ∧ IsBytes M ∧ IsBytes σ)
    (hl : pk.length < 2 ^ 64 ∧ M.length < 2 ^ 64 ∧ σ.length < 2 ^ 64) : ∃ r, Gives keccakOracle (Fips.verify pk M σ) r ∧
    ∀ l, l = (if pk.length = 2592 ∧ σ.length = 4627 ∧ M ≠ [] then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []] →
      C.events O PCode.verify.link [pk, M, σ, []] = l := by
  obtain ⟨r, a, b⟩ := verify_is keccakOracle pk M σ h
  have v : PCode.verify ∈ entries := by simp [entries]
  have m : marks O PCode.verify.link [pk, M, σ, []] = _ := ((congrArg noLeak (linked O _ v _)).trans (noLeak_expand _)).trans b
  have mem : PCode.verify.link ∈ shipped := List.mem_map.2 ⟨_, v, rfl⟩
  have z : ([] : Bytes).length < 2 ^ 64 ∧ AllBelow 256 [] := ⟨by decide, fun _ h => nomatch h⟩
  have w : ∀ b ∈ [pk, M, σ, []], b.length < 2 ^ 64 ∧ AllBelow 256 b := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨hl.1, h.1⟩, ⟨hl.2.1, h.2.1⟩, ⟨hl.2.2, h.2.2⟩, z, fun _ h => nomatch h⟩
  have n : Ev.fault ∉ trace O PCode.verify.link [pk, M, σ, []] := fun c => by
    have : Ev.fault ∈ marks O PCode.verify.link [pk, M, σ, []] := List.mem_filter.2 ⟨c, rfl⟩
    rw [m] at this
    split at this <;> simp at this
  exact ⟨r, a, fun l e => by rw [printed O _ mem _ w n, m, e]⟩
end MlDsa.OnProgram
