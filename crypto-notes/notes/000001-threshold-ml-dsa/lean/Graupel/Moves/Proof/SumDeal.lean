import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Graupel.Moves.Proof.SumPlan
/-! # Across resharing under adaptive corruption: the record of resharing is public, and held shares stay -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common Common.Hop
variable {L : Line} {Z : Type} {R : Z → Type}

theorem exists_onward (y : Call L) (r : Record L) : ∃ r' : Record L,
    (∀ (Z : Type) (R : Z → Type) T (cell : (z : Cell L) → Prog Z R z.Ans) flood s,
      Leaves (fun a => a.2.1 = r' ∧ ∀ m, r.held m → a.2.2.share m = s.share m) (serve T cell flood y (r, s))) ∧
    r'.fallen = r.fallen ∧ ∀ m, r.held m → r'.held m := by
  have same : r.fallen = r.fallen ∧ ∀ m, r.held m → r.held m := ⟨rfl, fun _ => id⟩
  have any {Z : Type} {R : Z → Type} {α β : Type} {P : β → Prop} {p : Prog Z R α} {f : α → Prog Z R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true _) fun a _ => h a
  rcases y with ⟨rid, q⟩ | ⟨rid, j, fresh, known⟩ | ⟨rid, i, x, known⟩ | ⟨rid, i, w⟩ | ⟨rid, i, name⟩ | ⟨rid, j, i⟩ | ⟨m, rid, fresh⟩ <;>
    simp only [serve]
  · split <;> exact ⟨_, fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, same⟩
  rotate_right 2
  iterate 2
    refine ⟨r, fun _ _ _ _ _ _ => ?_, same⟩
    split
    · exact leaves_map _ fun _ => ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  all_goals
    split
    swap; · exact ⟨r, fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, same⟩
    split
    swap; · exact ⟨r, fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, same⟩
  · apply Exists.intro; constructor
    · intro _ _ _ _ _ _; split <;> exact any fun _ => any fun _ => ⟨rfl, fun _ _ => rfl⟩
    · exact same
  · exact ⟨_, fun _ _ _ _ _ _ => leaves_map _ fun _ => ⟨rfl, fun _ _ => rfl⟩, same⟩
  · apply Exists.intro; constructor
    · intro _ _ _ _ _ _; split
      exacts [⟨rfl, fun _ _ => rfl⟩, any fun _ => any fun _ => ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩]
    · exact same
  · next y _ c =>
    have ne {m} (a : r.held m) : m ≠ (y.q.new, i) := fun e => c.2 (e ▸ a)
    exact ⟨_, fun _ _ _ _ _ _ => ⟨rfl, fun m a => update_of_ne (ne a) ..⟩, rfl, fun m a => (update_of_ne (ne a) ..).trans a⟩
/-- The record after a request. -/
def onward (y : Call L) (r : Record L) : Record L := (exists_onward y r).choose
theorem onward_fallen (y : Call L) (r) : (onward y r).fallen = r.fallen := (exists_onward y r).choose_spec.2.1
theorem onward_held (y : Call L) {r m} (a : r.held m) : (onward y r).held m := (exists_onward y r).choose_spec.2.2 m a
variable (T : Table) (cell : (z : Cell L) → Prog Z R z.Ans)
theorem serve_onward (flood y r s) : Leaves (fun a => a.2.1 = onward y r ∧ ∀ m, r.held m → a.2.2.share m = s.share m)
    (serve T cell flood y (r, s)) := (exists_onward y r).choose_spec.1 _ _ T cell flood s

/-! ## The steps read their tables through any routine -/
theorem stream_via (s : Stock L) (rid j i known) : s.stream cell rid j i known = (s.stream call rid j i known).via cell := by
  cases known
  exacts [(Common.via_map ..).trans (congrArg _ (via_call ..)) |>.symm, rfl]
theorem serve_via (flood : Option (Weights → PMF Values)) (y ρ) : serve T cell (flood.map fun f w => sample (f w)) y ρ =
    (serve T call (flood.map fun f w => sample (f w)) y ρ).via cell := by
  obtain ⟨r, s⟩ := ρ
  rcases y with ⟨rid, q⟩ | ⟨rid, j, fresh, known⟩ | ⟨rid, i, x, known⟩ | ⟨rid, i, w⟩ | ⟨rid, i, name⟩ | ⟨rid, j, i⟩ | ⟨m, rid, fresh⟩ <;>
    simp only [serve]
  · rfl
  · split
    swap; · rfl
    cases flood <;> simp only [via_ite, Common.via_bind, Common.via_map, via_call, Common.via_pure, via_each, ← stream_via, Option.map, Option.isSome]
  · split
    swap; · rfl
    simp only [via_ite, Common.via_map, Common.via_pure, via_each, ← stream_via]
  · split
    swap; · rfl
    cases flood <;> cases s.lists rid <;>
      simp only [via_ite, Common.via_bind, Common.via_pure, via_each, Option.map, via_sample]
  · split <;> rfl
  · simp only [via_ite, Common.via_map, Common.via_pure, ← stream_via]
  · cases s.written (m, rid, fresh) <;> simp only [via_ite, Common.via_map, Common.via_pure, via_call, Option.elim]
theorem fall_via (r : Record L) (m) (s : Stock L) : s.fall T cell r m = (s.fall T call r m).via cell := by
  have one (s : Stock L) (rid) : s.fit T cell r m rid = (s.fit T call r m rid).via cell := by
    simp only [Stock.fit]
    repeat' split
    all_goals rfl
  unfold Stock.fall
  induction r.names generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, Common.via_bind, ← one, ← ih]
end Graupel.Reshare.Moves.Deal
