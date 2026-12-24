import Moulin.Proof.Majority.String.RowAfter
import MoulinUnaided.Whole.Protocol
open MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open MoulinUnaided.Whole.Parts.Layouts (Open Small asks tally draws_calls)
open MoulinUnaided.Whole.SeedLayer (lower pulled)
open Shared.Gauss.Core (calls_map)
open Quantum (yields_map)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι Y : Type}

theorem open_lower : Open (lower (ProtocolLayer.face G) ι Y) (Ask.isOra ·.1) := by
  refine ⟨fun y h => Maj.open_face.outer y.1 h, fun e n h v x => ?_⟩
  rcases x with _ | _
  · exact ⟨h _ nofun, fun _ => trivial⟩
  · cases v
    exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
theorem open_hub : Open (Relaxed.coordinator (lower (ProtocolLayer.face G) ι Y)) (Sum.elim (Ask.isOra ·.1) fun _ => false) := by
  refine ⟨fun y h => ?_, fun e n h v x => ?_⟩
  · rcases y with y | _
    exacts [Maj.open_face.outer y.1 h, nomatch h]
  · rcases x with _ | _
    · exact ⟨h _ nofun, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
def plainly : (x : Ask G) → X (Reply x)
  | .up ⟨.ora z, _⟩ => (fun r => ((r, none), [])) <$> call z
  | x => (fun r => (r.1, [])) <$> PadLayer.answer x ⟨(.init, []), fun _ => none, 0⟩
variable {last : α → State G → X Bool} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
theorem small_bound (pads : Bool) : Layouts.Small (ProtocolLayer.bound pads last) (Ask.isOra ·.1) 1024 (tally ·.2.2.2.w.1) where
  toOpen := open_lower
  plain := ⟨fun y => plainly y.1, by
    rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
    cases x <;> try cases h
    cases i <;> exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩⟩
  init := (small hl pads).init
  calls
    | .base x, z => (small hl pads).calls (.base x) z
    | .draw .., _ => fun _ _ => trivial
    | .enter v e, z => (small hl pads).calls (.enter v { e with t := e.t.back }) z
  adds
    | .base x, z => (small hl pads).adds (.base x) z
    | .draw .., _ => fun _ _ => ⟨trivial, le_rfl⟩
    | .enter v e, z => (small hl pads).adds (.enter v { e with t := e.t.back }) z
  last := (small hl pads).last
end MoulinUnaided.Whole.Parts.Solvers
