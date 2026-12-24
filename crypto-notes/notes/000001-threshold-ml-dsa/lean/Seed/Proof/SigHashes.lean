import Seed.Proof.Sig
import Seed.Proof.PhaseKemTree
/-! # A forgery on a message is one on its digest, or shows a collision -/
noncomputable section
namespace Seed
open Classical Common
variable {Sd VK SK M D Rn Sg : Type} [Fintype Sd] [Nonempty Sd] (sig : Sig Sd VK SK D Rn Sg) (H : M → D)
theorem Sig.hashes : sig.Hashes H := fun B => by
  let h (s : Sd) (x : Option (M × Rn)) (log : List M) : Sig.Reply VK Sg x × List M :=
    match x with
    | none => ((sig.keygen s).1, log)
    | some y => (sig.sign (sig.keygen s).2 (H y.1) y.2, y.1 :: log)
  have e1 : sig.euf (Sig.onDigests H B) = chance h [] B fun o s log =>
      ∃ y ∈ o, sig.verify (sig.keygen s).1 (H y.1) y.2 ∧ H y.1 ∉ log.map H := by
    unfold Sig.euf Sig.onDigests chance
    congr 3
    funext s
    rw [lawWith_seq, show ([] : List D) = List.map H [] from rfl, Tree.law_via (h s) _ _ (List.map H)
      fun x log => by rcases x with _ | ⟨m, c⟩ <;> exact lawWith_call ..]
    simp only [lawWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun r => congrArg _ (propext ?_))
    obtain ⟨_ | y, log⟩ := r
    · simp only [Option.map_none, Option.mem_def, reduceCtorEq, false_and, exists_false]
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
  have e2 : (sig.hashed H).euf B = chance h [] B fun o s log =>
      ∃ y ∈ o, sig.verify (sig.keygen s).1 (H y.1) y.2 ∧ y.1 ∉ log := by
    unfold Sig.euf
    congr 1
  have e3 : sig.clash H B = chance h [] B fun o _ log => ∃ y ∈ o, ∃ m ∈ log, m ≠ y.1 ∧ H m = H y.1 := by
    unfold Sig.clash
    congr 1
  rw [e1, e2, e3, Tree.chance_run, Tree.chance_run, Tree.chance_run]
  refine le_trans (Tree.toReal_mono' _ _ fun o s xs ⟨y, hy, v, n⟩ => ?_) (Tree.toReal_or' _ _ _ _)
  by_cases c : H y.1 ∈ (Tree.run (h s) [] xs).map H
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 c
    exact .inr ⟨y, hy, m, hm, fun k => n (k ▸ hm), e⟩
  · exact .inl ⟨y, hy, v, c⟩
end Seed
