import Stateless.Steps.Proof.Realizes.Lock.Inv
import Stateless.Steps.Proof.Realizes.Grow
import Stateless.Proof.Sessions.Defs
/-! # Two runs in step: one session shows that a message of steps 6 to 8 is clear

Two sessions at one view have one header and one `μ`, and steps 6 to 8 read the message through `μ` alone. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Session label send6 send7 send8 Takes7 Pass7 chal ofFn_label_muOf)

variable {P : Setup} (X : Fix P)
/-- The message is that of the game of sessions in the session `s`, but for its tags. -/
def ClearAt (s : Sess) (m : Payload P) : Prop :=
  let v := X.values (muOf X.H X.pk s.S.msg)
  match m with
  | .sealed _ => True
  | .six m => ∃ d, m = moveClaims d (send6 v s.S)
  | .seven m => ∃ d, m = moveClaims d (send7 X.H X.pk X.t v s.S (send6 v s.S))
  | .eight m => Takes7 X.H X.pk X.t v s.S (send7 X.H X.pk X.t v s.S (send6 v s.S)) ∧
      ∃ d, m = moveFinals d (send8 v s.S (send7 X.H X.pk X.t v s.S (send6 v s.S)))
variable {X} {T : Table P} {s s' : Sess} {views : ℕ → B64} {slots : ℕ → Slots} {n : ℕ} {m : Payload P}
/-- A clear message at a view of the session `s`. -/
theorem Clear.at {V : B64} (c : X.Clear T V m) (H : Hist T s.blank (s.S.label X.H X.pk) views slots n) (e : views n = V) :
    X.ClearAt s m := c s views slots n H e
theorem ClearAt.congr (c : X.ClearAt s m) (h : s.header = s'.header) (l : s.S.label X.H X.pk = s'.S.label X.H X.pk) :
    X.ClearAt s' m := by
  obtain ⟨k, p, msg, D, E₁, E₂, it⟩ := s
  obtain ⟨k', p', msg', D', E₁', E₂', it'⟩ := s'
  simp only [Sess.header, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have e : muOf X.H X.pk msg = muOf X.H X.pk msg' := by
    rw [← ofFn_label_muOf X.H X.pk msg, ← ofFn_label_muOf X.H X.pk msg']; exact congrArg _ l
  have hc (v) : chal X.H X.pk v ⟨msg, D, E₁, E₂, it⟩ = chal X.H X.pk v ⟨msg', D, E₁, E₂, it⟩ := by
    funext i; simp only [chal, e]
  have hp (v m) : Pass7 X.H X.pk X.t v ⟨msg, D, E₁, E₂, it⟩ m = Pass7 X.H X.pk X.t v ⟨msg', D, E₁, E₂, it⟩ m := by
    funext i; unfold Pass7; rw [hc]; rfl
  have h7 (v m) : send7 X.H X.pk X.t v ⟨msg, D, E₁, E₂, it⟩ m = send7 X.H X.pk X.t v ⟨msg', D, E₁, E₂, it⟩ m := by
    unfold send7; rw [hp]; rfl
  have ht (v m) : Takes7 X.H X.pk X.t v ⟨msg, D, E₁, E₂, it⟩ m = Takes7 X.H X.pk X.t v ⟨msg', D, E₁, E₂, it⟩ m := by
    unfold Takes7; rw [hc]; rfl
  unfold ClearAt at c ⊢
  dsimp only at c ⊢
  rw [e, h7] at c
  rcases m with m | m | m | m
  · trivial
  · exact c
  · exact c
  · dsimp only at c ⊢
    rw [ht] at c
    exact c
/-- **One session at the view is enough.** -/
theorem clear_of (i : Inj T) (H : Hist T s.blank (s.S.label X.H X.pk) views slots n) (c : X.ClearAt s m) :
    X.Clear T (views n) m := fun s' _ _ _ H' e =>
  have u := H.unique i H' e.symm
  c.congr (s' := s') u.2.1 u.1
end Stateless.Steps.Ops.Fix
