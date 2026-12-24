import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.PartyModel
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

def OkKeeps {α : Type} (P : α → Prop) (r : Result α) : Prop := ∀ y, r = .ok y → P y

theorem okKeeps_bind_eq {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = Result.ok y) :
    ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hm : x.match with
  | ok a => have e := Result.match.isOk.1 hm; subst e; exact ⟨a, rfl, by simpa using h⟩
  | vis e k => have e' := Result.match.isVis.1 hm; subst e'; simp at h
  | div => have e := Result.match.isDiv.1 hm; subst e; simp at h
theorem okKeeps_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkKeeps P (pure a) := fun y e => by
  have : a = y := Result.ok_injective e
  exact this ▸ h
theorem okKeeps_ok {α : Type} {P : α → Prop} {a : α} (h : P a) : OkKeeps P (.ok a) := okKeeps_pure h
theorem okKeeps_bind {α β : Type} {P : β → Prop} {x : Result α} {f : α → Result β} (h : ∀ a, OkKeeps P (f a)) :
    OkKeeps P (x >>= f) := fun y e => by
  obtain ⟨a, -, e⟩ := okKeeps_bind_eq e
  exact h a y e
theorem okKeeps_fail {α : Type} {P : α → Prop} (e : Aeneas.Std.Error) : OkKeeps P (.fail e) := fun _ h =>
  absurd h Aeneas.Std.fail_not_ok
theorem okKeeps_bind' {α β : Type} {P : β → Prop} {Q : α → Prop} {x : Result α} {f : α → Result β} (hx : OkKeeps Q x)
    (h : ∀ a, Q a → OkKeeps P (f a)) : OkKeeps P (x >>= f) := fun y e => by
  obtain ⟨a, ea, e⟩ := okKeeps_bind_eq e
  exact h a (hx a ea) y e
theorem okKeeps_map' {α β : Type} {P : β → Prop} {Q : α → Prop} {x : Result α} {f : α → β} (hx : OkKeeps Q x)
    (h : ∀ a, Q a → P (f a)) : OkKeeps P (f <$> x) := by
  rw [map_eq_pure_bind]
  exact okKeeps_bind' hx fun a ha => okKeeps_pure (h a ha)
theorem okKeeps_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a : Result α} (h : OkKeeps P a) :
    OkKeeps P (if c then a else .fail .panic) := by
  split
  · exact h
  · exact okKeeps_fail _
theorem okKeeps_mono {α : Type} {P Q : α → Prop} {r : Result α} (h : OkKeeps P r) (u : ∀ a, P a → Q a) : OkKeeps Q r :=
  fun y e => u y (h y e)

namespace PartyQ
variable {D B J : Type}
def Same (q q' : PartyQ D B J) : Prop := q'.committee = q.committee ∧ q'.approvals = q.approvals

theorem same_refl (q : PartyQ D B J) : Same q q := ⟨rfl, rfl⟩
theorem same_trans {q q' q'' : PartyQ D B J} (a : Same q q') (b : Same q' q'') : Same q q'' :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem same_dropSteps (q : PartyQ D B J) (o : ℕ) : Same q (q.dropSteps o) := ⟨rfl, rfl⟩
theorem same_sound (q : PartyQ D B J) : Same q q.sound.2 := by
  unfold sound; split <;> exact ⟨rfl, rfl⟩
theorem same_afterStep (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (h : Host) : Same q (q.afterStep stood h) := by
  unfold afterStep; split <;> exact ⟨rfl, rfl⟩
theorem same_dropIfEnded (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (o : ℕ) : Same q (q.dropIfEnded stood o) := by
  unfold dropIfEnded; split <;> exact ⟨rfl, rfl⟩
theorem same_settle (q : PartyQ D B J) (r o n : ℕ) (c : Chain D) (stood : Stood (DoneQ B) EndQ) :
    Same q (q.settle r o n c stood).2 := by
  have h := same_dropIfEnded q stood o
  unfold settle; split <;> exact ⟨h.1, h.2⟩

theorem same_advance (run : RunQ D B) (q : PartyQ D B J) (r o : ℕ) (c : Chain D) (n : ℕ) (g : Option Got) :
    OkKeeps (fun y => Same q y.2) (q.advance run r o c n g) := by
  unfold advance
  rcases e1 : q.sound with ⟨e, q1⟩
  have h1 : Same q q1 := by have := same_sound q; rw [e1] at this; exact this
  cases e with
  | error e => exact okKeeps_pure h1
  | ok u =>
    cases u
    refine okKeeps_bind fun y => ?_
    obtain ⟨stood, c', h'⟩ := y
    change OkKeeps _ (if ¬ Fits stood c' then .fail .panic else match (q1.afterStep stood h').sound with
      | (.error e, q) => pure (.error e, q)
      | (.ok (), q) => pure (q.settle r o n c' stood))
    split
    · exact okKeeps_fail _
    rcases e2 : (q1.afterStep stood h').sound with ⟨e, q2⟩
    have h2 : Same q q2 := same_trans (same_trans h1 (same_afterStep q1 stood h'))
      (by have := same_sound (q1.afterStep stood h'); rw [e2] at this; exact this)
    cases e with
    | error e => exact okKeeps_pure h2
    | ok u => cases u; exact okKeeps_pure (same_trans h2 (same_settle q2 r o n c' stood))

theorem same_begin (run : RunQ D B) (q : PartyQ D B J) (batch : Option ℕ) (c : Chain D) :
    OkKeeps (fun y => Same q y.2.2) (q.begin run batch c) := by
  unfold begin; split
  · exact okKeeps_map' (same_advance run _ _ _ _ _ _) fun a h => same_trans ⟨rfl, rfl⟩ h
  · exact okKeeps_fail _

theorem same_step (run : RunQ D B) (q : PartyQ D B J) (r : ℕ) (reply : Bytes × Bytes × ℕ) :
    OkKeeps (fun y => Same q y.2) (q.step run r reply) := by
  unfold step
  split
  · next e q1 heq => have h1 := same_sound q; rw [heq] at h1; exact okKeeps_pure h1
  · next q1 heq =>
    have h1 := same_sound q; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · split
      · exact okKeeps_pure h1
      · split
        · exact okKeeps_fail _
        · exact okKeeps_mono (same_advance run _ _ _ _ _ _) fun y h => same_trans h1 (same_trans ⟨rfl, rfl⟩ h)

theorem same_showEnd (run : RunQ D B) (q : PartyQ D B J) (r : ℕ) : OkKeeps (fun y => Same q y.2) (q.showEnd run r) := by
  unfold showEnd
  split
  · next e q1 heq => have h1 := same_sound q; rw [heq] at h1; exact okKeeps_pure h1
  · next q1 heq =>
    have h1 := same_sound q; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · refine okKeeps_bind' (same_advance run _ _ _ _ _ _) fun y hy => ?_
      have h2 := same_trans h1 (same_trans ⟨rfl, rfl⟩ hy)
      split
      · exact okKeeps_pure h2
      · exact okKeeps_pure h2
      · exact okKeeps_fail _
end PartyQ
end Refine.MoulinMajorityFull
