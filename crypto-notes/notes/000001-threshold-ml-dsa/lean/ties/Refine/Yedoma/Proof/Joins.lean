import Refine.Yedoma.Statement.Joins
import Refine.Yedoma.Proof.Layout.Whole
import Refine.Yedoma.Proof.Profile
/-! # A batch starts on the own request -/
namespace Refine.Yedoma.Proof

theorem startsOwn : StartsOwn := by
  intro X E laws G k salt r o l a hk ho hl e
  unfold Batch.start at e
  split at e; · cases e
  next h1 =>
  split at e; · cases e
  split at e; · cases e
  simp only [not_or, not_not] at h1
  have sizes := h1.1.sizes
  obtain ⟨y, ey, hy⟩ := layoutReturns E laws G.profile k.terms r.preparers o (l.map (·.new)) ho (by
    simp only [List.forall_mem_map]; intro c hc; have := (hl c hc).2.2.1; simp only [lanes]; omega)
  rw [Option.mem_def] at ey
  simp only [ey, Option.bind_eq_bind, Option.bind_some] at e
  match y, hy, e with
  | .error _, _, e => cases e
  | .ok (L, P), hy, e =>
    obtain ⟨n, R, pl, ep, -, -, st⟩ := hy _ rfl
    obtain ⟨z, ez, e⟩ := Option.map_eq_some_iff.1 e
    cases z with
    | error _ => cases e
    | ok z => exact ⟨(laws.serves.admits _ _ _ _ _ _ _ _ hk pl ez).1, h1.2.1, h1.2.2, fun s =>
      laws.serves.guarded _ _ _ _ _ _ _ _ pl ez (by rw [st.guards, show L.profile = _ from ep, Profile.guarding, if_pos s]; rfl)⟩

end Refine.Yedoma.Proof
