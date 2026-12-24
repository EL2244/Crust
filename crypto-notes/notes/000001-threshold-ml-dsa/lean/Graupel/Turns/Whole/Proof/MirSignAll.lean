import Graupel.Turns.Whole.Proof.MirBatchAll
import Graupel.Turns.Whole.Proof.MirSignReply
import Graupel.Turns.Whole.Proof.MirSignTell
/-! Graupel with tokens: each step of a party keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
namespace Ground
variable (G : Ground F Z C) {s : State E} {r : ℕ}
theorem keeps_sign (h : s.run r = .idle) (S rid I msg) : G.Keeps s r (.opening S rid I msg) :=
  G.sign_keeps h S rid I msg
theorem keeps_approval (S rid D msg) : G.Keeps s r (.approval S rid D msg) := G.approval_keeps s r S rid D msg
theorem keeps_opened {t rid view μ x kept} (h : s.run r = .opened t rid view μ x kept) (o) : G.Keeps s r (.openers o) :=
  G.opened_keeps h o
theorem keeps_told {t rid view live} (h : s.run r = .told t rid view live) (v) : G.Keeps s r (.values v) :=
  G.told_keeps h v
theorem keeps_locked {t rid view live} (h : s.run r = .locked t rid view live) (a x) : G.Keeps s r (.reply a x) :=
  G.locked_keeps h a x
/-- Each step of a party keeps the relation. -/
theorem keeps (s : State E) (r : ℕ) (x : Input) : G.Keeps s r x := by
  cases h : s.run r <;> cases x
  case idle.start => exact G.keeps_start h _
  case coinCommitted.coinCommitments => exact G.keeps_commitments h _
  case coinOpened.coinOpeners => exact G.keeps_coin h _
  case bound.bodies => exact G.keeps_bodies h _
  case idle.opening => exact G.keeps_sign h _ _ _ _
  case opened.openers => exact G.keeps_opened h _
  case told.values => exact G.keeps_told h _
  case locked.reply => exact G.keeps_locked h _ _
  all_goals first
    | exact G.keeps_approval _ _ _ _
    | intro i g l w _ _ all m _
      have h' : (s.bare G.offset).run r = (s.run r).bare := rfl
      rw [h] at h'
      simp only [step, thin, h, h', Run.bare]
      exact .pure (.refuse all m)
end Ground
end Graupel.Turns.Whole.Mirror
