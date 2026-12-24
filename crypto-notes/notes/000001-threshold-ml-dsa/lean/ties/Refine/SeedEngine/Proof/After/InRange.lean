import Refine.SeedEngine.Statement.After
import Refine.SeedEngine.Proof.Plan.Reduced
/-! # The calls that take residues return on vectors in range alone -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

theorem first_step {α β : Type} {m : Result α} {f : α → Result β} {p : β → Prop} (h : (m >>= f) ⦃ p ⦄) : ∃ x, m = ok x ∧ f x ⦃ p ⦄ := by
  induction m using Result.cases with
  | _ => first | exact ⟨_, rfl, by simpa using h⟩ | simp at h
theorem past {α β : Type} {m : Result α} {f : α → Result β} {p : β → Prop} {q : Prop} (h : (m >>= f) ⦃ p ⦄) (k : ∀ x, f x ⦃ p ⦄ → q) : q :=
  let ⟨x, _, h⟩ := first_step h; k x h
theorem returns {α : Type} {m : Result α} {a : α} (h : m = ok a) : m ⦃ _ => True ⦄ := h ▸ (spec_ok _).2 trivial
theorem in_range {β : Type} {d ring} {f : store.Data → Result β} {p} (h : (store.Data.reduced d ring >>= f) ⦃ p ⦄) : InRange ring d := by
  obtain ⟨_, e, -⟩ := first_step h
  exact Range.of_reduced (returns e)
theorem node_of {P : Plan} {i : Usize} {n} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) P.nodes i = ok n) :
    n = node P i.val := by
  have g := returns h
  by_cases c : i.val < P.nodes.val.length
  · have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) P.nodes i ⦃ x => x = node P i.val ⦄ := by
      step as ⟨x, hx⟩
      rw [hx, node, getElem!_pos P.nodes.val _ c]
    rw [h] at this
    exact (spec_ok n).1 this
  · simp [alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt c)] at g
theorem takesInRange_holds : TakesInRange := by
  refine ⟨Range.reduced_eq, fun r r' i => ⟨fun l => ⟨fun e => ?_, ?_⟩, fun l => ?_, fun l e => ?_, fun l => ⟨fun e => ?_, fun e => ?_⟩⟩⟩
  · refine past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => ?_
    obtain ⟨n, e, h⟩ := first_step h
    exact node_of e ▸ in_range h
  · rintro (e | e)
    · simpa [InRange] using past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => in_range h
    · simpa [InRange] using past (returns e) fun _ h => past h fun _ h => in_range h
  · rintro (e | e)
    · exact past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => in_range h
    · exact past (returns e) fun _ h => past h fun _ h => in_range h
  · exact past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => in_range h
  · simpa [InRange] using past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => in_range h
  · simpa [InRange] using past (returns e) fun _ h => past h fun _ h => past h fun _ h => past h fun _ h => in_range h

end Refine.SeedEngine.Batch.Proof.After
