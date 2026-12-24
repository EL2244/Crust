import Refine.MoulinMajorityFull.Proof.PartyTakes
/-! # The numbers of runs stay within the count of starts

The code collects the keys of its maps of runs into vectors. Bounded limits these keys, and so the lengths of the
vectors, and each call of the model keeps it. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

namespace PartyQ
variable {D B J : Type}
/-- The number r lies from 1 to the count of runs that the process has started. -/
def InRange (q : PartyQ D B J) (r : ℕ) : Prop := 1 ≤ r ∧ r ≤ q.started
/-- The count of starts is below 2^64, and each waiting run, signing session and ready batch has a number in range. -/
def Bounded (q : PartyQ D B J) : Prop :=
  q.started < 2 ^ 64 ∧ (∀ r, (q.waiting r).isSome → q.InRange r) ∧ (∀ r, (q.phases r).isSome → q.InRange r) ∧
    ∀ r, (q.ready r).isSome → q.InRange r

theorem bounded_dropSteps {q : PartyQ D B J} (h : q.Bounded) (o : ℕ) : (q.dropSteps o).Bounded := by
  refine ⟨h.1, fun r hr => ?_, h.2.2.1, fun r hr => ?_⟩
  · apply h.2.1 r
    simp only [dropSteps] at hr
    cases e : q.waiting r with
    | none => rw [e] at hr; simp at hr
    | some x => simp
  · apply h.2.2.2 r
    simp only [dropSteps] at hr
    by_cases c : r = o
    · subst c; simp at hr
    · rwa [Function.update_of_ne c] at hr

theorem bounded_sound {q : PartyQ D B J} (h : q.Bounded) : q.sound.2.Bounded := by
  unfold sound; split
  · exact h
  · exact ⟨h.1, fun _ hr => by simp at hr, h.2.2.1, fun _ hr => by simp at hr⟩

theorem bounded_afterStep {q : PartyQ D B J} (h : q.Bounded) (stood : Stood (DoneQ B) EndQ) (hs : Host) :
    (q.afterStep stood hs).Bounded := by
  unfold afterStep; split <;> exact h
theorem bounded_dropIfEnded {q : PartyQ D B J} (h : q.Bounded) (stood : Stood (DoneQ B) EndQ) (o : ℕ) :
    (q.dropIfEnded stood o).Bounded := by
  unfold dropIfEnded; split
  · exact bounded_dropSteps h o
  · exact h
theorem bounded_settle {q : PartyQ D B J} (h : q.Bounded) {r : ℕ} (hr : q.InRange r) (o n : ℕ) (c : Chain D)
    (stood : Stood (DoneQ B) EndQ) : (q.settle r o n c stood).2.Bounded := by
  have h1 := bounded_dropIfEnded h stood o
  have hr1 : (q.dropIfEnded stood o).InRange r := by unfold dropIfEnded; split <;> exact hr
  unfold settle; split
  all_goals first
    | exact h1
    | exact bounded_dropSteps h1 o
    | exact ⟨h1.1, fun r' hr' => by
        by_cases e : r' = r
        · subst e; exact hr1
        · simp only [Function.update_of_ne e] at hr'; exact h1.2.1 r' hr', h1.2.2.1, h1.2.2.2⟩
    | exact ⟨h1.1, h1.2.1, h1.2.2.1, fun r' hr' => by
        by_cases e : r' = r
        · subst e; exact hr1
        · simp only [Function.update_of_ne e] at hr'; exact h1.2.2.2 r' hr'⟩

theorem bounded_advance (run : RunQ D B) {q : PartyQ D B J} (h : q.Bounded) {r : ℕ} (hr : q.InRange r) (o : ℕ) (c : Chain D)
    (n : ℕ) (g : Option Got) : OkKeeps (fun y => y.2.Bounded) (q.advance run r o c n g) := by
  unfold advance
  split
  · next e q1 heq => have := bounded_sound h; rw [heq] at this; exact okKeeps_pure this
  · next q1 heq =>
    have h1 := bounded_sound h; rw [heq] at h1
    have hs1 := same_sound q; rw [heq] at hs1
    have r1 : q1.InRange r := by
      unfold sound at heq; split at heq <;> (cases heq <;> exact hr)
    refine okKeeps_bind fun y => ?_
    obtain ⟨stood, c', h'⟩ := y
    change OkKeeps _ (if ¬ Fits stood c' then .fail .panic else match (q1.afterStep stood h').sound with
      | (.error e, q) => pure (.error e, q)
      | (.ok (), q) => pure (q.settle r o n c' stood))
    split
    · exact okKeeps_fail _
    split
    · next e q2 heq2 =>
      have := bounded_sound (bounded_afterStep h1 stood h'); rw [heq2] at this; exact okKeeps_pure this
    · next q2 heq2 =>
      have h2 := bounded_sound (bounded_afterStep h1 stood h'); rw [heq2] at h2
      have r2 : q2.InRange r := by
        have e3 : (q1.afterStep stood h').InRange r := by unfold afterStep; split <;> exact r1
        unfold sound at heq2; split at heq2 <;> (cases heq2 <;> exact e3)
      exact okKeeps_pure (bounded_settle h2 r2 o n c' stood)

theorem started_advance (run : RunQ D B) (q : PartyQ D B J) (r o : ℕ) (c : Chain D) (n : ℕ) (g : Option Got) :
    OkKeeps (fun y => y.2.started = q.started) (q.advance run r o c n g) := by
  have ss : ∀ q' : PartyQ D B J, q'.sound.2.started = q'.started := fun q' => by unfold sound; split <;> rfl
  have sa : ∀ (q' : PartyQ D B J) st hs, (q'.afterStep st hs).started = q'.started := fun q' st hs => by
    unfold afterStep; split <;> rfl
  have sd : ∀ (q' : PartyQ D B J) st o, (q'.dropIfEnded st o).started = q'.started := fun q' st o => by
    unfold dropIfEnded; split <;> rfl
  have se : ∀ (q' : PartyQ D B J) r o n c st, (q'.settle r o n c st).2.started = q'.started := fun q' r o n c st => by
    have := sd q' st o; unfold settle; split <;> exact this
  unfold advance
  split
  · next e q1 heq => have := ss q; rw [heq] at this; exact okKeeps_pure this
  · next q1 heq =>
    have h1 := ss q; rw [heq] at h1
    refine okKeeps_bind fun y => ?_
    obtain ⟨stood, c', h'⟩ := y
    change OkKeeps _ (if ¬ Fits stood c' then .fail .panic else match (q1.afterStep stood h').sound with
      | (.error e, q) => pure (.error e, q)
      | (.ok (), q) => pure (q.settle r o n c' stood))
    split
    · exact okKeeps_fail _
    have h2 := ss (q1.afterStep stood h'); rw [sa] at h2
    split
    · next e q2 heq2 => rw [heq2] at h2; exact okKeeps_pure (h2.trans h1)
    · next q2 heq2 => rw [heq2] at h2; exact okKeeps_pure ((se q2 r o n c' stood).trans (h2.trans h1))

theorem bounded_begin (run : RunQ D B) {q : PartyQ D B J} (h : q.Bounded) (batch : Option ℕ) (c : Chain D) :
    OkKeeps (fun y => y.2.2.Bounded ∧ y.2.2.InRange y.1) (q.begin run batch c) := by
  unfold begin
  split
  · next hlt =>
    have h' : ({ q with started := q.started + 1 } : PartyQ D B J).Bounded :=
      ⟨hlt, fun r hr => ⟨(h.2.1 r hr).1, Nat.le_succ_of_le (h.2.1 r hr).2⟩,
        fun r hr => ⟨(h.2.2.1 r hr).1, Nat.le_succ_of_le (h.2.2.1 r hr).2⟩,
        fun r hr => ⟨(h.2.2.2 r hr).1, Nat.le_succ_of_le (h.2.2.2 r hr).2⟩⟩
    have hr : ({ q with started := q.started + 1 } : PartyQ D B J).InRange (q.started + 1) := ⟨by omega, le_refl _⟩
    have hb' := bounded_advance run h' hr (batch.getD (q.started + 1)) c 1 none
    have hs := started_advance run ({ q with started := q.started + 1 } : PartyQ D B J) (q.started + 1)
      (batch.getD (q.started + 1)) c 1 none
    exact okKeeps_map' (Q := fun y : Except EndQ StepQ × PartyQ D B J => y.2.Bounded ∧ y.2.started = q.started + 1)
      (fun y e => ⟨hb' y e, hs y e⟩) fun y hy =>
        ⟨hy.1, show 1 ≤ q.started + 1 ∧ q.started + 1 ≤ y.2.started by rw [hy.2]; omega⟩
  · exact okKeeps_fail _

theorem bounded_unwait {q : PartyQ D B J} (h : q.Bounded) (r : ℕ) :
    ({ q with waiting := Function.update q.waiting r none } : PartyQ D B J).Bounded :=
  ⟨h.1, fun r' hr' => by
    by_cases e : r' = r
    · subst e; simp at hr'
    · simp only [Function.update_of_ne e] at hr'; exact h.2.1 r' hr', h.2.2.1, h.2.2.2⟩

theorem bounded_step (run : RunQ D B) {q : PartyQ D B J} (h : q.Bounded) (r : ℕ) (reply : Bytes × Bytes × ℕ) :
    OkKeeps (fun y => y.2.Bounded) (q.step run r reply) := by
  unfold step
  split
  · next e q1 heq => have := bounded_sound h; rw [heq] at this; exact okKeeps_pure this
  · next q1 heq =>
    have h1 := bounded_sound h; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · next owner flight c hw =>
      split
      · exact okKeeps_pure h1
      · split
        · exact okKeeps_fail _
        · exact bounded_advance run (bounded_unwait h1 r) (h1.2.1 r (by rw [hw]; rfl)) owner c (flight + 1) _

theorem bounded_showEnd (run : RunQ D B) {q : PartyQ D B J} (h : q.Bounded) (r : ℕ) :
    OkKeeps (fun y => y.2.Bounded) (q.showEnd run r) := by
  unfold showEnd
  split
  · next e q1 heq => have := bounded_sound h; rw [heq] at this; exact okKeeps_pure this
  · next q1 heq =>
    have h1 := bounded_sound h; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · next owner flight c hw =>
      refine okKeeps_bind' (bounded_advance run (bounded_unwait h1 r) (h1.2.1 r (by rw [hw]; rfl)) owner c flight _)
        fun y hy => ?_
      split
      · exact okKeeps_pure hy
      · exact okKeeps_pure hy
      · exact okKeeps_fail _
end PartyQ
end Refine.MoulinMajorityFull
