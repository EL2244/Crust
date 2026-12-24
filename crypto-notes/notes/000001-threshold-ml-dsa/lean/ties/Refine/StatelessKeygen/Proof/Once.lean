import Refine.StatelessKeygen.Proof.OnceComplaints
/-! # The claim on what a party writes once -/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

namespace Once
theorem finish_same (E : Setting) (p x) : (E.finish p x).2 = { p with disk.last := (E.finish p x).2.disk.last } := by
  unfold Setting.finish
  split
  · rfl
  · dsimp only; split_ifs <;> rfl
  · rfl
theorem named_same (E : Setting) (p x) : (E.nameCoordinator p x).2 = { p with disk.named := (E.nameCoordinator p x).2.disk.named } := by
  unfold Setting.nameCoordinator; split_ifs <;> rfl
theorem on_view {C : Calls} {j u sk d p} (e : C.on j u sk d = .ok p) : p.view = none := by
  unfold Calls.on at e
  split_ifs at e
  cases e; rfl
theorem bind_ok {α β : Type} {x : Except nunatak_stateless.Abort α} {f : α → Except nunatak_stateless.Abort β} {b}
    (e : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases e
  · exact ⟨_, rfl, e⟩
end Once

open Once in
theorem writesOnce_holds : WritesOnce where
  stays E p x := ⟨answer E p x, finish E p x, named E p x⟩
  chains _ _ _ := trans
  backed E p x p' h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (New.answer p x).2
    · rw [finish_same]; exact ⟨fun _ => .inl, fun _ => .inl⟩
    · rw [named_same]; exact ⟨fun _ => .inl, fun _ => .inl⟩
  starts := ⟨fun C j u sk d x p h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e
    · exact on_view e.symm
    · unfold Calls.redraw at e
      split_ifs at e
      exact on_view e.symm
    · obtain ⟨_, -, e⟩ := bind_ok e.symm
      exact on_view e
    · obtain ⟨_, -, e⟩ := bind_ok e.symm
      obtain ⟨q, g, e⟩ := bind_ok e
      have := on_view g
      split_ifs at e
      split at e
      · split at e
        · split_ifs at e
          cases e; exact this
        · cases e
      · cases e; exact this, fun E p x => ⟨by rw [finish_same], by rw [named_same]⟩⟩
  banned _ p rq b n := ⟨(silent p rq b n).1, fun r e => ⟨((silent p rq b n).2 r e).1, viewless p rq b n e⟩⟩
  bound E p rq r p' e m hm := by
    have := (bound (E := E) p rq m hm).2 r (by rw [e])
    rwa [e] at this
  complaints _ _ _ _ _ e := proved e
  needs E p rq r p' e := by
    have h := request E p rq
    rw [e] at h
    exact (h.2 r rfl).1
  cubes E p commits ends r p' e := by
    simp only [Setting.step, Setting.onCubes, Setting.onView] at e
    split at e
    swap; · cases e
    rename_i v hv
    split_ifs at e with c1 c2 c3
    · cases e
    · cases e
    swap; · cases e
    cases e
    refine ⟨v, hv, by_contra fun n => c2 (.inl n), ?_, _, ?_, ?_, c3⟩
    · cases m : p.disk.commits
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, by_contra fun n => c1 ⟨_, m, n⟩⟩
    · simp
    · intro i hi y hy
      simp only [if_neg hi, Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have a := List.find?_some hx
      have b := List.mem_reverse.1 (List.mem_of_find?_eq_some hx)
      simp only [decide_eq_true_eq] at a
      obtain ⟨rfl, a⟩ := a
      exact ⟨x.2.2, b, a⟩

end Refine.StatelessKeygen
