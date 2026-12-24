import Gyre.Async.Witness.Model.Stage

namespace Gyre.Async

namespace Wit

def playDrop (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => runK c F (p σ) σ fun σ1 =>
    runK c F (sendsNew σ1) σ1 fun σ2 => runK c F (arrivalsAll 0 σ2) σ2 fun τ =>
      match τ with
      | ⟨procs, _, sigs⟩ => ih ⟨procs, [], sigs⟩ k) ps

/-- The same play, where the later phases are evaluated as a value of their own. -/
def dropEach (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => runK c F (p σ) σ fun σ1 =>
    runK c F (sendsNew σ1) σ1 fun σ2 => runK c F (arrivalsAll 0 σ2) σ2 fun τ =>
      match τ with
      | ⟨procs, _, sigs⟩ => ih ⟨procs, [], sigs⟩ k && true) ps
theorem playDrop_each : playDrop = dropEach := by
  funext c F ps; simp only [playDrop, dropEach, Bool.and_true]

def withOld (old : List (Ev ℕ (ℕ × Msg ℕ Z))) (τ : St) : St := ⟨τ.procs, old ++ τ.net, τ.sigs⟩

variable {c : Ctx Z Z ℕ} {F : Faults}

theorem withOld_step (a : Ac) (τ τ' : St) (hr : ∃ old, c.Reachable F (withOld old τ)) (h : c.step F a τ = some τ') :
    ∃ old, c.Reachable F (withOld old τ') :=
  hr.imp fun old hr => Relation.ReflTransGen.tail hr ⟨_, (step_graft (σ := ⟨[], old, []⟩) (by simp [Idle]) h).2⟩

theorem playDrop_inv {ps : List (St → List Ac)} {σ : St} {k : St → Bool} (hs : ∃ old, c.Reachable F (withOld old σ))
    (h : playDrop c F ps σ k = true) : ∃ τ, (∃ old, c.Reachable F (withOld old τ)) ∧ k τ = true := by
  induction ps generalizing σ with
  | nil => exact ⟨σ, hs, h⟩
  | cons p t ih =>
    obtain ⟨σ1, h1, h⟩ := runK_inv withOld_step hs h
    obtain ⟨σ2, h2, h⟩ := runK_inv withOld_step h1 h
    obtain ⟨⟨procs, net, sigs⟩, ⟨old, h3⟩, h⟩ := runK_inv withOld_step h2 h
    exact ih (σ := ⟨procs, [], sigs⟩) ⟨old ++ net, by simpa [withOld] using h3⟩ h

theorem fails_of_drop (hg : c.Good) (hc : PreFree c) {ps : List (St → List Ac)} {t : St → Bool} {Q : St → Prop}
    (h : playDrop c F ps State.init (fun σ => noLuckIn c σ && t σ) = true)
    (ht : ∀ σ old, t (withOld old σ) = t σ) (hq : ∀ σ, t σ = true → ¬ Q σ) : c.Fails F Q := by
  obtain ⟨σ, ⟨old, hσ⟩, h⟩ := playDrop_inv (σ := State.init) ⟨[], Relation.ReflTransGen.refl⟩ h
  rw [Bool.and_eq_true] at h
  exact ⟨hg, _, hσ, noLuckIn_sound (σ := withOld old σ) hc h.1, hq _ ((ht σ old).trans h.2)⟩

end Wit

end Gyre.Async
