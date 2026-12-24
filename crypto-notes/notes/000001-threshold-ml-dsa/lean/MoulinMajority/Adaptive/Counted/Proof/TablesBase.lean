import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # Reading a scope -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {β π : ℕ} {D : Finset (Party G)} {j : Party G} {S : SessionView G} {d : Transcript G} {v w : Val}

namespace Scope
variable (h : Scope β D j S d w)
include h
theorem readFallen : Var w D flags (placeCode 0) 1 := ⟨fun _ => ⟨_, _, run_place 0 w, h.fallen, le_rfl⟩⟩
theorem readParty [Fair G] : Var w j seat (placeCode 1) 3 := ⟨fun _ => ⟨_, _, run_place 1 w, ⟨h.party, h.party ▸ seat_size j⟩, le_rfl⟩⟩
theorem readCrew : Var w S.own (atSeats d.task (holding d.task)) (placeCode 2) 5 := ⟨fun _ => ⟨_, _, run_place 2 w, h.crew, le_rfl⟩⟩
theorem readSaid : Var w d (digest β) (placeCode 3) 7 := ⟨fun _ => ⟨_, _, run_place 3 w, h.said, le_rfl⟩⟩
theorem ok : d.task.Ok := h.said.1.2.1
theorem mem_seats {i : Party G} : i ∈ seats d.task ↔ i ∈ d.task.parties := by rw [Code.mem_seats, h.home.2.1, union_empty]
theorem few [Fair G] : (seats d.task).length ≤ 128 := by simpa [seats, Task.partyList, Task.receiverList, h.home.2.1] using card_old h.ok
end Scope
section
variable {α γ : Type} {s a b m m' : ℕ} {r : Task G → Cost.Rep α} {r' : Task G → Cost.Rep γ} {P : Finset (Party G) → Party G → Transcript G → α → Prop}
  {f : Finset (Party G) → Party G → SessionView G → Transcript G → α → γ} {x : α} {c c' : Code}
def Part.code (H : Part k s a b r r' P f) : Code := Made.code H
instance {H : Part k s a b r r' P f} : Sized H.code s := ⟨H.choose_spec.2⟩
/-- A call of a part on the scope w. -/
theorem Part.ev (H : Part k s a b r r' P f) [Lends E G k β π] (hs : Scope β D j S d w) (h : Ev E v () (same w) c m)
    (h' : Ev E v x (r d.task) c' m') (p : P D j d x) : Ev E v (f D j S d x) (r' d.task) (.comp H.code (.pair c c')) (m + m' + (a + b * π) + 2) :=
  use2 h h' fun _ u e q => (show _ = w from e) ▸ Made.spec H E β π D j S d w x u hs q p
end
end MoulinMajority.Adaptive.Code
