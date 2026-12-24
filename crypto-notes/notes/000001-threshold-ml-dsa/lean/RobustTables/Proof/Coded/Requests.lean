import RobustTables.Statement.Coded.Sworn.Requests
import RobustTables.Proof.Requests
import RobustTables.Proof.Coded.Counts

/-! # Accounts on finite data: the simulator passes requests on one for one -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables Function Classical Firm Coded Coded.Sworn Coded.Sworn.Counting
open MoulinCores (Costs costs_iff)
open RobustTables.Sworn.Counting (costs_foldlM)
namespace Requests
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party} (C' : Finset p.Party) {α : Type}

def onDeeds : Bytes ⊕ Deed Y C → ℕ | .inl _ => 1 | .inr (.move x _) => 1088 * x.Requests.toNat | _ => 0
abbrev onInner : Inner Y C → ℕ := Sum.elim onMoves fun _ => 0
theorem played (x : X.Move) : Costs onInner (play (Y := Y) (C := C) x) (1088 * x.Requests.toNat) := costs_inner _ le_rfl
theorem priced (F : X.Front) : Priced (falsePorts (Y := Y) (C := C) F) onInner 0 where
  early z := played (.ask z)
  late z := played (.late (.ask z))
  extra z := by
    rcases z with z | z
    · cases z with
      | pad l y t => exact (costs_inner _ le_rfl).bind (b := 0) (fun _ => Costs.ite (played (.late (.ask (.known l)))).map (costs_inner _ le_rfl)) le_rfl
      | _ => exact costs_inner _ le_rfl
    · exact costs_inner _ le_rfl
  known z := costs_inner _ le_rfl
  world src side := (costs_inner _ le_rfl).bind (fun _ => costs_foldlM (a := 0) (fun _ y => (played (.late (.masks y))).map) _ _) le_rfl
  told j y := by cases y; exacts [played (.judge ..), played (.late (.judge ..))]
  holds j n l := played (.late (.sign j n l))
theorem costs_unsworn {A : Player Y C α} {n} (hA : Costs onDeeds A n) : Costs onMoves (unsworn C' A) n := by
  refine After.costs_aside _ ((Costs.sample _ 0).bind (fun b => Costs.map (costs_feignedSteps (fun _ => rfl) (Costs.serve ?_ hA _) _ _)) (zero_add _).le)
  rintro x ⟨⟨F, made⟩, O⟩
  have rest (y : Deed Y C) (m) : Costs (atop Y C onInner 0 0) ((fun r => (r.1, (F, made), r.2)) <$> deed C' (falsePorts F) F O True y) m :=
    (((costs_deed (priced F) C' F O True y).le (weight_zero (.inr y)).le).le (Nat.zero_le m)).map
  rcases x with z | x
  · exact (costs_port (costs_inner _ le_rfl)).map
  · cases x with
    | move x b =>
      refine Costs.ite trivial ?_
      cases x with
      | name y m n => exact (costs_port (played (Ledger.trimmed (.name y m n)))).map
      | _ => exact (costs_port (played _)).map
    | _ => exact rest _ _
end Requests
open Requests

attribute [local irreducible] Costs Law.Calls in
theorem codedRequests : CodedRequests := fun _ _ _ _ _ C C' Q ν μ _ _ _ hh hr k => costs_iff.1 (costs_all C C' Q ν μ (fun w => costs_unsworn C'
  (((costs_iff.2 (hh w)).add ((costs_iff.2 (hr w)).times 1088)).mono (fun x => by rcases x with z | x <;> (try cases x) <;> simp [onDeeds]) le_rfl)) k)

end RobustTables
