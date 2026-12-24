import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Proof.Active.Across
/-! # The logs of the two protocols give one verdict -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools openedC)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}

def acrossC (w : Log (heardC Q T L n).onBoard) : Log (openedC Q T L n).onBoard := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
variable (w : Log (heardC Q T L n).onBoard)
theorem step_memC {i k x o l} : .step i k x o l ∈ (acrossC w).events ↔ .step i k x o l ∈ w.events := by
  simp only [acrossC, List.mem_map]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_eqC : w.Started = (acrossC w).Started := by funext i k t; simp only [Log.Started, step_memC]
theorem corrupt_eqC : w.Corrupt = (acrossC w).Corrupt := by
  funext i
  simp only [Log.Corrupt, acrossC, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eqC : w.Noted = (acrossC w).Noted := by funext i k y; simp only [Log.Noted, step_memC]
theorem alikeC : Alike (boardC Q T L n) (OneKey.boardC Q T L n) w (acrossC w) :=
  { started := started_eqC w, corrupt := corrupt_eqC w, noted := noted_eqC w
    party := funext₂ fun c P => show (∃ i : ℕ, i = c ∧ P i) = ∃ i : ℕ, i = c ∧ P i from rfl
    given := funext fun _ => show False = False from rfl
    echo := funext₂ fun _ _ => show none = none from rfl
    tolerates := funext₂ fun c B => show (B.card < c.T ∧ B.card ≤ c.T - 1) = (B.card < c.T ∧ B.card ≤ c.T - 1) from rfl
    mobile := show False = False from rfl }
theorem allows_eqC : (boardC Q T L n).allows w = (OneKey.boardC Q T L n).allows (acrossC w) := by
  funext i k x; simp only [boardC, OneKey.boardC, capped, started_eqC]
/-- The goals of forging and of delivering read both logs alike. -/
theorem unanswered_eqC (a) : (loggedC ((boardC Q T L n).unanswered 4) a w).via (forget T) =
    OneKey.loggedC ((OneKey.boardC Q T L n).unanswered 4) a (acrossC w) := by
  simp only [loggedC, OneKey.loggedC, onLog, Model.unanswered, Model.forged, Model.valid, via_bind, via_pure, forget_inner, (alikeC w).protects,
    (alikeC w).new, (alikeC w).answered]
theorem notes_eqC : w.notes = (acrossC w).notes := by
  funext i k
  simp only [Log.notes, acrossC, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun e => by cases e <;> rfl)
theorem delivered_eqC (a) : (loggedC (boardC Q T L n).delivered a w).via (forget T) = OneKey.loggedC (OneKey.boardC Q T L n).delivered a (acrossC w) := by
  simp only [loggedC, OneKey.loggedC, onLog, Model.delivered, Log.signed, via_bind, via_pure, via_mapM, (alikeC w).live, notes_eqC]
  refine congrArg (· >>= _) (congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun y => ?_)))
  cases y <;> first | rfl | exact forget_inner _
end MoulinUnaided.Active
