import Gyre.Async.Proof.Runs.RunCalm
import Gyre.Async.Proof.Runs.RunEnter
import Gyre.Async.Proof.Runs.RunOutGive
import Gyre.Async.Proof.Runs.RunRound

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

def acksOf (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (r : ℕ → ℕ) : Acks A :=
  positions4.map fun j => (j, r j, c.encryptShare (j - 1) s j (r j) (giveAt c s pub j 0))

def EchoFact (s : Sid ℕ A) (e : Entry ℕ A) (y : Fact ℕ A) : Prop :=
  y = .echoed e ∨ y = .held e ∨ ∃ l, y = .got s l (.echo e) ∨ y = .made s l (.echo e) ∨ y = .sent s l (.echo e)

theorem CalmAt.readFix {j : ℕ} {x : Proc ℕ A} (h : CalmAt c s D j x) (acks : Acks A) :
    CalmAt c s D j (readProc x s.hd.sequencer (.fix s acks)) := by
  refine ⟨h.up, h.party, h.life, ?_, h.held, h.greeted, h.pts⟩
  obtain ⟨sh, hl⟩ := h.live
  refine ⟨sh, ?_⟩
  unfold Ctx.live at hl ⊢
  split_ifs at hl with hc
  rw [if_pos]
  · exact hl
  · simp only [Ctx.current, Proc.lg, Log.isOpen, Log.certified, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp [Ctx.current, Proc.lg, readProc, logWith, Log.isOpen, Log.certified, hc.2]
    exact ⟨of_decide_eq_true hc.1.1, of_decide_eq_false hc.1.2⟩

theorem CalmAt.holdFix {j : ℕ} {x : Proc ℕ A} (h : CalmAt c s D j x) (acks : Acks A) :
    CalmAt c s D j (JoinRun.addMem [.held (.fix s acks)] x) := by
  refine ⟨h.up, h.party, h.life, ?_, ?_, fun l hl hj => ?_, fun d hd => ?_⟩
  · rw [live_addMem (by simp)]; exact h.live
  · have := h.held
    simpa [JoinRun.addMem, Proc.heldDec, Entry.dec] using this
  · rw [frames_addMem]; simpa using h.greeted l hl hj
  · have := h.pts d hd
    simpa [JoinRun.addMem, Proc.ptsOn] using this

end JoinRun
end Gyre.Async
