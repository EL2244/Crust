import NistP.Small.Going.Goes
/-! # The empty program, which is the reading of a refused text, meets the statements that compare traces only, and is not Going -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Taint NistP.Small.Rust
theorem empty_alike {X f nIn nOut seen} : Alike ⟨[], []⟩ X f nIn nOut nOut seen := fun _ _ _ _ _ _ s t _ _ _ _ _ r q => by
  have k {m v m' s} (r : Runs ⟨[], []⟩ X f (arguments ⟨[], []⟩ nIn nOut) m v m' s) : s = [.call f (arguments ⟨[], []⟩ nIn nOut)] := by
    obtain ⟨k, r⟩ := runs_iff.1 r
    cases k <;> simp [run, stuck, see, bind_run, act_run, -bind_pure_comp] at r
    obtain ⟨_, _, _, _, _, rfl⟩ := r; rfl
  exact ⟨(k r).trans (k q).symm, fun o a b => by omega⟩
/-- STATUS: the empty program meets AnyWatched in mode derived. -/
theorem empty_derived (b cpu a n) : AnyWatched b cpu a n .derived ⟨[], []⟩ := fun _ _ => empty_alike
/-- STATUS: and AnySteady where the digest is shifted. -/
theorem empty_shifted (b : Build) (cpu n) (h : (b.D cpu).form.bits < 8 * min n (b.D cpu).form.size) : AnySteady b cpu 2 n ⟨[], []⟩ := fun _ _ => by
  rw [Build.first, if_pos ⟨rfl, h⟩]; exact empty_alike
/-- STATUS: it is not Going. -/
theorem empty_not_going (b cpu a n f nIn nOut) : ¬ Going b cpu a n f nIn nOut ⟨[], []⟩ := fun h => nomatch h.1
end NistP.Small.Watch
