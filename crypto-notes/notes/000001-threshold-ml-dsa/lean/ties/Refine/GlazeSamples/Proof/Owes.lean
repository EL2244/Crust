import Refine.GlazeSamples.Statement.Owes
import Refine.GlazeSamples.Main
/-! # The public load -/
noncomputable section
namespace Refine.GlazeSamples.Owing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_samples Classical
open GlazeLasting (Alike Write need need_then outcome branch_ok branch_err)

theorem of_ok {O μ fresh b marks l} (h : Loaded.of O μ fresh b marks = .ok l) : l.store.record l.marks = marks ∧ l.owed = false ∧ l.load = fresh := by
  unfold Loaded.of at h
  cases e : Store.read μ b with
  | error _ => rw [e] at h; cases h
  | ok σ =>
    rw [e] at h
    have h : (need (σ.record (number (marks.take 4)) = marks) .Faulty >>= _) = .ok l := h
    rw [need_then] at h
    split at h
    · next c => cases h; exact ⟨c, rfl, rfl⟩
    · cases h
theorem none_marked [Load.Laws] {L l} (h : IsLoaded L l) : L.mark (Array.to_slice (Std.Array.empty Usize)) (Array.to_slice (Std.Array.empty U64))
    ⦃ r => IsWrite r.1 ⟨l.store.record l.marks, l.load⟩ ∧ IsLoaded r.2 { l with owed := true } ⦄ :=
  Load.Laws.mark _ _ h (fun _ hj => by cases hj) rfl
theorem owes : Owes := by
  refine ⟨fun w m μ fresh b marks hm hf => ?_, fun O μ fresh b marks l w h => ?_, fun w m b marks L l e h o => ?_⟩
  · obtain ⟨_, k⟩ := Main.stored.1 w
    unfold store.load Loaded.owing
    refine spec_bind (k.load b marks hm hf) fun r hr => ?_
    cases r <;> cases e : Loaded.of _ μ fresh.id (bytes b.val) (bytes marks.val) <;> simp only [e, Alike] at hr
    swap
    · subst hr; simp only [branch_err, bind_tc_ok, GlazeLasting.Store.residual, spec_ok]; rfl
    simp only [branch_ok, bind_tc_ok, lift]
    refine spec_bind (none_marked hr) fun ⟨W, L⟩ ⟨x, y⟩ => (spec_ok _).2 ⟨y, ?_⟩
    rw [(of_ok e).1, (of_ok e).2.2] at x; exact x
  · unfold Loaded.owing at h
    cases e : Loaded.of O μ fresh b marks with
    | error _ => rw [e] at h; cases h
    | ok l₀ =>
      rw [e] at h; cases h
      obtain ⟨r, o, n⟩ := of_ok e
      refine ⟨by simp only [Loaded.marked, need_then]; simp, fun load set => ?_, fun w' => ?_, ?_⟩
      · simp only [Loaded.admits, need_then]; split <;> simp
      · cases w'; simp only [Loaded.written, r, n, true_and]; split <;> simp_all <;> tauto
      · simp only [Loaded.written, r, n, and_self, if_true]; rw [← o, ← n]
  · obtain ⟨_, -⟩ := Main.stored.1 w
    obtain ⟨⟨W, L'⟩, e1, x, y⟩ := spec_imp_exists (none_marked h)
    obtain ⟨⟨r, L''⟩, e2, u, v⟩ := spec_imp_exists (Load.Laws.written y x)
    have s : ({ l with owed := true } : Loaded).written ⟨l.store.record l.marks, l.load⟩ = (.ok (), l) := by
      simp only [Loaded.written, and_self, if_true]; rw [← Bool.eq_false_iff.2 o]
    rw [s] at u v
    refine ⟨L', W, L'', ?_, ?_, v⟩
    · simp only [store.load, e, branch_ok, bind_tc_ok, lift, e1]; rfl
    · cases r <;> simp only [outcome] at u <;> first | exact e2 | cases u
end Refine.GlazeSamples.Owing
