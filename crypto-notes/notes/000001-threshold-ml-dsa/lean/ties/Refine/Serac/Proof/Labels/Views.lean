import Refine.Serac.Proof.Labels.Fixed
import Refine.Serac.Proof.Once.Cases
noncomputable section
namespace Refine.Serac.Proof.Trails
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.profile (Profile)
open Common (Bytes)

variable {p : Profile} {s v v' : Shown}
/-- w₁ is that of the top. -/
def Topped (p : Profile) (v : Shown) : Prop := v.w1 = (afterTop p v v.top).w1
theorem after (top : ℕ) : (afterTop p v top).mu = v.mu ∧ Topped p (afterTop p v top) := by simp only [Topped, afterTop, and_self]
theorem take_keeps {n b ok} (e : take p v n b = .ok (v', ok)) : v'.mu = v.mu ∧ ((n ≠ 0 → Topped p v) → Topped p v') := by
  unfold take at e
  split at e
  · cases e
  split at e
  · cases h : tops p v.parts b <;> rw [h] at e <;> cases e
    exact ⟨(after _).1, fun _ => (after _).2⟩
  · rename_i c
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 (Signing.orElse_ok e)
    dsimp only at h
    split at h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h <;> exact ⟨rfl, fun q => q c⟩
theorem view_reply {t : Trail} {b} (e : (Trail.reply t b).view p s = some v') : ∃ v ok, t.view p s = some v ∧ take p v t.replies b = .ok (v', ok) := by
  obtain ⟨v, h, e⟩ := Option.bind_eq_some_iff.1 e
  cases q : take p v t.replies b with
  | error _ => rw [q] at e; cases e
  | ok y => rw [q] at e; cases e; exact ⟨v, y.2, h, q⟩
theorem view_keeps {t : Trail} : ∀ {v}, t.view p s = some v → v.mu = s.mu ∧ (0 < t.replies → Topped p v) := by
  induction t with
  | start => intro v e; cases e; exact ⟨rfl, nofun⟩
  | kit t _ ih => exact ih
  | reply t b ih =>
    intro v' e
    obtain ⟨v, ok, h, q⟩ := view_reply e
    exact ⟨(take_keeps q).1.trans (ih h).1, fun _ => (take_keeps q).2 fun n => (ih h).2 (Nat.pos_of_ne_zero n)⟩

theorem labelled_holds : Labelled := by
  intro π η sh a a' x x' t h
  refine ⟨⟨h.names.2.1.symm, (view_keeps h.view).1⟩, (view_keeps h.view).2, fun h' e1 e2 => ⟨h.names.1.symm.trans h'.names.1, ?_⟩⟩
  have v : x.view = x'.view := Option.some.inj (h.view.symm.trans (e1 ▸ e2 ▸ h'.view))
  have told : Model.told sh x = Model.told sh x' := by
    have := h.replies.symm.trans h'.replies
    unfold Model.told
    split_ifs at this ⊢ <;> omega
  have kit : (x.kit.elim 0 fun κ => Model.nameOf η κ.1) = x'.kit.elim 0 fun κ => Model.nameOf η κ.1 := by
    have := h.names.2.2.symm.trans h'.names.2.2
    cases q : x.kit <;> cases q' : x'.kit <;> simp_all
  simp only [Model.view, v, told, kit]

end Refine.Serac.Proof.Trails
