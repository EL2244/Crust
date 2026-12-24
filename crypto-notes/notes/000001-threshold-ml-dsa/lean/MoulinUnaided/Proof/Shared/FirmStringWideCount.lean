import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Shared.FirmStringAfter
import MoulinUnaided.Proof.Shared.RowAfter
import MoulinUnaided.Whole.Parts.Rules
open Shared.Gauss MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Firm.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.SeedLayer (Taking)
open _root_.Common (Game Layer Gains Nothing Sends)
open Common.Hop (raise)
open MoulinUnaided.Whole.Parts.Layouts (tally via_calls Small)
open Quantum (yields_bind)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (k : Kit G) (last : α → State G → Moulin.Proof.FirmUp.Book → Moulin.Proof.Box.X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

omit k in
abbrev quiet : Taking (ProtocolLayer.face G) α := { booked true last with last := fun _ _ => pure false }
omit k in
theorem small : Layouts.Small (quiet last) (Join.Ask.isOra ·.1) 1024 (tally ·.1.2.2.2.w.1) := by
  have S := Solvers.small_bound (G := G) (last := fun (_ : α) (_ : State G) => pure false) (fun _ _ => trivial) true
  refine ⟨S.toOpen, ⟨fun y => Solvers.plainly y.1, ?_⟩, rfl, fun x z => ?_, fun x z => ?_, fun _ _ => trivial⟩
  · rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
    cases x <;> try cases h
    cases i <;> exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩
  · cases x
    exacts [Core.calls_map _ (S.calls (.base _) z.1), fun _ _ => trivial, Core.calls_map _ (S.calls (.enter ..) z.1)]
  · cases x
    exacts [yields_bind.2 (S.adds (.base _) z.1), fun _ _ => ⟨trivial, le_rfl⟩, yields_bind.2 (S.adds (.enter ..) z.1)]
omit k in
theorem around_quiet : (booked true last).around = (quiet last).around := funext₂ fun x _ => by cases x <;> rfl
end MoulinUnaided.Whole.Parts.Firm.Wide
