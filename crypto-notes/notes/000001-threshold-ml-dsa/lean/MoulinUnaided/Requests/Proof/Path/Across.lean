import MoulinUnaided.Requests.Proof.Path.Opened
import MoulinUnaided.Proof.Active.Across
import Common.Threshold.Refused.Proof.Paired
/-! # The logs of the two protocols give one verdict -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State)
open Active hiding inner
open Bare (opened)
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}

/-- Drops the reader of a stream and hashes its input. -/
def forget (T : Tools (Z.setup C R)) : (y : Ora (Z.setup C R)) → Prog (OneKey.Ora (Z.setup C R)) (OneKey.Ora.Ans _) (Active.Ora.Ans _ y)
  | .inl z => .ask (.inl z) .ret
  | .inr (.inl (.inl _)) => pure ()
  | .inr (.inl (.inr _)) => pure False
  | .inr (.inr y) => .ask (.inr (y.2.handle, T.engine.flat y.2)) .ret
theorem forget_inner {β : Type} (p : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer β) : (Active.inner p).via (forget T) = OneKey.inner p := by
  rw [Active.inner, via_via]; rfl
def across (w : Log (heard Q T L n).onBoard) : Log (opened Q T L n).onBoard := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
variable (w : Log (heard Q T L n).onBoard)
theorem step_mem {i k x o l} : .step i k x o l ∈ (across w).events ↔ .step i k x o l ∈ w.events := by
  simp only [across, List.mem_map]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_eq : w.Started = (across w).Started := by funext i k t; simp only [Log.Started, step_mem]
theorem corrupt_eq : w.Corrupt = (across w).Corrupt := by
  funext i
  simp only [Log.Corrupt, across, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (across w).Noted := by funext i k y; simp only [Log.Noted, step_mem]
theorem alike : Alike (board Q T L n) (Bare.board Q T L n) w (across w) :=
  { started := started_eq w, corrupt := corrupt_eq w, noted := noted_eq w
    party := funext₂ fun c P => show (∃ i : ℕ, i = c ∧ P i) = ∃ i : ℕ, i = c ∧ P i from rfl
    given := funext fun _ => show False = False from rfl
    echo := funext₂ fun _ _ => show none = none from rfl
    tolerates := funext₂ fun c B => show (B.card < c.T ∧ B.card ≤ c.T - 1) = (B.card < c.T ∧ B.card ≤ c.T - 1) from rfl
    mobile := show False = False from rfl }
theorem alike' : Alike (board Q T L n).bearing (Bare.board Q T L n).bearing w (across w) :=
  let a := alike w
  ⟨a.started, a.corrupt, a.noted, a.party, a.given, a.echo, funext₂ fun _ _ => show True = True from rfl, a.mobile⟩
theorem allows_eq : (board Q T L n).allows w = (Bare.board Q T L n).allows (across w) := by
  funext i k x; simp only [board, Bare.board, started_eq]
/-- The goals of forging and of delivering read both logs alike. -/
theorem unanswered_eq (a) : (logged ((board Q T L n).bearing.unanswered 4) a w).via (forget T) =
    Bare.logged ((Bare.board Q T L n).bearing.unanswered 4) a (across w) := by
  simp only [logged, Bare.logged, onLog, Model.unanswered, Model.forged, Model.valid, via_bind, via_pure, forget_inner, (alike' w).protects,
    (alike' w).new, (alike w).answered]
theorem notes_eq : w.notes = (across w).notes := by
  funext i k
  simp only [Log.notes, across, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun e => by cases e <;> rfl)
theorem delivered_eq (a) : (logged (board Q T L n).delivered a w).via (forget T) = Bare.logged (Bare.board Q T L n).delivered a (across w) := by
  simp only [logged, Bare.logged, onLog, Model.delivered, Log.signed, via_bind, via_pure, via_mapM, (alike w).live, notes_eq]
  refine congrArg (· >>= _) (congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun y => ?_)))
  cases y <;> first | rfl | exact forget_inner _
end MoulinUnaided.Requests
