import Refine.Nunatak.Proof.Joined.Defs
import Nunatak.Engine.Keygen.Proof.Coupling.Next
import Nunatak.Whole.Proof.Natural
/-! # A party keeps its share only in a step that ends at stage 10 -/
noncomputable section
namespace Refine.Nunatak.Joined
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Whole (Raw)
open _root_.Nunatak.Whole.Bytes (RunCall RunReply realRuns)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen)

section Step
variable {G : FieldQ} {κ : Kem} {st : PState G κ}
theorem ends_take (h : st.kept = none) (r j box) : Couple.Ends (fun y => y.2.kept = none) (st.take r j box) := by
  unfold PState.take
  split
  · refine .skip fun _ => ?_
    dsimp only
    split <;> refine .skip fun _ => ?_ <;> split <;> exact .skip fun _ => .skip fun _ => .pure h
  · exact .fail
theorem ends_takes (h : st.kept = none) (r box) (l : List Party) :
    Couple.Ends (fun s => s.kept = none) (l.foldlM (fun st j => do pure (← st.take r j box).2) st) := by
  induction l generalizing st with
  | nil => exact .pure h
  | cons j l ih => rw [List.foldlM_cons]; exact .bind (.bind (ends_take h r j box) fun _ e => .pure e) fun _ e => ih e
theorem ends_step (h : st.kept = none) (ext expand box) :
    Couple.Ends (fun o => o.2.kept = none ∨ o.2.stage = 10) (st.step ext expand box) := by
  unfold PState.step
  split
  case h_6 =>
    unfold PState.round₅
    dsimp only
    split
    · repeat' first | exact .fail | exact .pure (.inl ‹_›) | refine .bind (ends_take ‹_› ..) fun (_, _) _ => ?_ | refine .skip fun _ => ?_ | split | dsimp only
    · split <;> repeat' first | exact .fail | exact .pure (.inl ‹_›) | refine .bind (ends_take ‹_› ..) fun (_, _) _ => ?_ | refine .bind (P := (·.kept = none)) (.pure ‹_›) fun _ _ => ?_ | refine .skip fun _ => ?_ | split | dsimp only
  case h_9 =>
    unfold PState.round₈
    refine .skip fun _ => .bind (ends_takes h ..) fun _ e => ?_
    repeat' first | exact .pure (.inl e) | refine .skip fun _ => ?_ | split | dsimp only
  case h_10 =>
    unfold PState.last
    repeat' first | exact .pure (.inr rfl) | refine .skip fun _ => ?_ | split | dsimp only
  case h_11 => exact .fail
  all_goals
    simp only [PState.round₀, PState.round₁, PState.round₂, PState.round₃, PState.round₄, PState.round₆, PState.round₇]
    repeat' first | exact .fail | exact .pure (.inl ‹_›) | refine .bind (ends_take ‹_› ..) fun (_, _) _ => ?_ | refine .skip fun _ => ?_ | split | dsimp only
end Step

end Refine.Nunatak.Joined
