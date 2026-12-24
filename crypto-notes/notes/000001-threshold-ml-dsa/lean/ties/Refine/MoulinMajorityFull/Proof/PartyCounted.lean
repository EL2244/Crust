import Refine.MoulinMajorityFull.Proof.PartyState
import Refine.MoulinMajorityFull.Proof.PartyTakes
/-! # Starts and approvals are at most the calls of a process

The count bounds the lengths of the code's maps, which withdrawals and drops collect into vectors.
Proof.PartyCountedAll shows that a start gives it and that each call keeps it. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

/-- f is true at n values at most. -/
def FewTrue (f : Dig → Bool) (n : ℕ) : Prop := ∃ S : Finset Dig, S.card ≤ n ∧ ∀ d, f d = true → d ∈ S
/-- f has an entry at n values at most. -/
def FewSome {V : Type} (f : Dig → Option V) (n : ℕ) : Prop := ∃ S : Finset Dig, S.card ≤ n ∧ ∀ d, (f d).isSome → d ∈ S

/-- The number of runs started and the numbers of approved messages, in the participant and in the Signer, are each at
most the number of calls that the process has taken. -/
def SignerQ.Counted {B W : Type} (s : SignerQ B W) : Prop :=
  s.party.started ≤ s.calls ∧ FewTrue s.party.messages s.calls ∧ FewSome s.messages s.calls

namespace PartyQ
variable {D B J : Type}
def Msg (q q' : PartyQ D B J) : Prop := q'.messages = q.messages ∧ q'.started = q.started

theorem msg_trans {q q' q'' : PartyQ D B J} (a : Msg q q') (b : Msg q' q'') : Msg q q'' := ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem msg_dropSteps (q : PartyQ D B J) (o : ℕ) : Msg q (q.dropSteps o) := ⟨rfl, rfl⟩
theorem msg_sound (q : PartyQ D B J) : Msg q q.sound.2 := by
  unfold sound; split <;> exact ⟨rfl, rfl⟩
theorem msg_afterStep (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (h : Host) : Msg q (q.afterStep stood h) := by
  unfold afterStep; split <;> exact ⟨rfl, rfl⟩
theorem msg_dropIfEnded (q : PartyQ D B J) (stood : Stood (DoneQ B) EndQ) (o : ℕ) : Msg q (q.dropIfEnded stood o) := by
  unfold dropIfEnded; split <;> exact ⟨rfl, rfl⟩
theorem msg_settle (q : PartyQ D B J) (r o n : ℕ) (c : Chain D) (stood : Stood (DoneQ B) EndQ) :
    Msg q (q.settle r o n c stood).2 := by
  have h := msg_dropIfEnded q stood o
  unfold settle; split <;> exact ⟨h.1, h.2⟩

theorem msg_advance (run : RunQ D B) (q : PartyQ D B J) (r o : ℕ) (c : Chain D) (n : ℕ) (g : Option Got) :
    OkKeeps (fun y => Msg q y.2) (q.advance run r o c n g) := by
  unfold advance
  rcases e1 : q.sound with ⟨e, q1⟩
  have h1 : Msg q q1 := by have := msg_sound q; rw [e1] at this; exact this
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
    have h2 : Msg q q2 := msg_trans (msg_trans h1 (msg_afterStep q1 stood h'))
      (by have := msg_sound (q1.afterStep stood h'); rw [e2] at this; exact this)
    cases e with
    | error e => exact okKeeps_pure h2
    | ok u => cases u; exact okKeeps_pure (msg_trans h2 (msg_settle q2 r o n c' stood))

theorem msg_begin (run : RunQ D B) (q : PartyQ D B J) (batch : Option ℕ) (c : Chain D) :
    OkKeeps (fun y => y.2.2.messages = q.messages ∧ y.2.2.started = q.started + 1) (q.begin run batch c) := by
  unfold begin; split
  · exact okKeeps_map' (msg_advance run _ _ _ _ _ _) fun a h => ⟨h.1, h.2⟩
  · exact okKeeps_fail _

theorem msg_step (run : RunQ D B) (q : PartyQ D B J) (r : ℕ) (reply : Bytes × Bytes × ℕ) :
    OkKeeps (fun y => Msg q y.2) (q.step run r reply) := by
  unfold step
  split
  · next e q1 heq => have h1 := msg_sound q; rw [heq] at h1; exact okKeeps_pure h1
  · next q1 heq =>
    have h1 := msg_sound q; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · split
      · exact okKeeps_pure h1
      · split
        · exact okKeeps_fail _
        · exact okKeeps_mono (msg_advance run _ _ _ _ _ _) fun y h => msg_trans h1 (msg_trans ⟨rfl, rfl⟩ h)

theorem msg_showEnd (run : RunQ D B) (q : PartyQ D B J) (r : ℕ) : OkKeeps (fun y => Msg q y.2) (q.showEnd run r) := by
  unfold showEnd
  split
  · next e q1 heq => have h1 := msg_sound q; rw [heq] at h1; exact okKeeps_pure h1
  · next q1 heq =>
    have h1 := msg_sound q; rw [heq] at h1
    split
    · exact okKeeps_pure h1
    · refine okKeeps_bind' (msg_advance run _ _ _ _ _ _) fun y hy => ?_
      have h2 := msg_trans h1 (msg_trans ⟨rfl, rfl⟩ hy)
      split
      · exact okKeeps_pure h2
      · exact okKeeps_pure h2
      · exact okKeeps_fail _
end PartyQ

end Refine.MoulinMajorityFull
