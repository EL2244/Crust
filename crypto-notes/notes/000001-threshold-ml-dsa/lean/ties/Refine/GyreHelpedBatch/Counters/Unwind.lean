import Refine.GyreHelpedBatch.Statement.Play.Oracle
/-! # The walk back along digests

The reduction walks from a digest back to the name of a batch, for one step more than the digests that it has seen. A walk that needs
more steps visits a digest twice and never arrives, so no larger count changes the result. -/
namespace Refine.GyreHelpedBatch.Play.Hashed
open Classical Finset
open List (ofFn)
variable (seen : List (Inp × Common.Dig))

theorem unwind_succ : ∀ (f : ℕ) (d : Common.Bytes) {r}, unwind seen f d = some r → unwind seen (f + 1) d = some r
  | 0, _, _, h => by simp [unwind] at h
  | f + 1, d, r, h => by
    rw [unwind] at h ⊢
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    rw [e, Option.bind_some]
    split at h
    · rwa [if_pos ‹_›]
    · rw [if_neg ‹_›]
      split at h
      · split at h
        · obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [if_pos ‹_›, unwind_succ f _ u]; rfl
        · cases h
      · cases h

/-- The digests seen from which the walk arrives within `f` steps. -/
noncomputable def near (f : ℕ) : Finset Common.Bytes := (seen.map fun x => ofFn x.2).toFinset.filter fun d => (unwind seen f d).isSome

theorem mem_near {f d r} (h : unwind seen f d = some r) : d ∈ near seen f := by
  refine mem_filter.2 ⟨?_, by simp [h]⟩
  cases f with
  | zero => simp [unwind] at h
  | succ f =>
    rw [unwind] at h
    obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩)

theorem many : ∀ (f : ℕ) (d : Common.Bytes) {r}, unwind seen (f + 1) d = some r → unwind seen f d = none → f + 1 ≤ #(near seen (f + 1))
  | 0, _, _, h, _ => card_pos.2 ⟨_, mem_near seen h⟩
  | f + 1, d, r, h, no => by
    have sub : near seen (f + 1) ⊂ near seen (f + 2) := by
      refine (ssubset_iff_of_subset fun e he => ?_).2 ⟨d, mem_near seen h, fun m => by simpa [no] using (mem_filter.1 m).2⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_filter.1 he).2
      exact mem_near seen (unwind_succ seen _ _ hy)
    refine Nat.succ_le_of_lt (lt_of_le_of_lt ?_ (card_lt_card sub))
    rw [unwind] at h no
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    rw [e, Option.bind_some] at no
    split at h
    · rw [if_pos ‹_›] at no; cases no
    · rw [if_neg ‹_›] at no
      split at h
      · split at h
        · obtain ⟨y, u, -⟩ := Option.map_eq_some_iff.1 h
          simp only [‹x.1.2 = _›, if_pos ‹x.1.1 = _›] at no
          exact many f _ u (Option.map_eq_none_iff.1 no)
        · cases h
      · cases h

/-- Each count of steps above the number of digests seen gives the same result. -/
theorem unwind_same (d : Common.Bytes) : ∀ k, unwind seen (seen.length + 1 + k) d = unwind seen (seen.length + 1) d
  | 0 => rfl
  | k + 1 => by
    rw [← unwind_same d k]
    cases a : unwind seen (seen.length + 1 + k) d with
    | some r => exact unwind_succ seen _ _ a
    | none =>
      refine Option.eq_none_iff_forall_ne_some.2 fun r b => ?_
      have := (many seen (seen.length + 1 + k) d b a).trans ((card_filter_le _ _).trans (List.toFinset_card_le _))
      rw [List.length_map] at this; omega
end Refine.GyreHelpedBatch.Play.Hashed
