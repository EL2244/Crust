import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeAdds
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Leak
import MoulinUnaided.Whole.Pairwise.Prf
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Late
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (lasts)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (rules tally)
variable {G : MoulinUnaided.Box.Setup} {α : Type} {last : α → State G → X Bool}
variable (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
omit hl
theorem last_calls (c b) (m : Sim G) : Law.Calls c (pure (Sim.last b m) : MoulinUnaided.Box.Boxed Box.Output) 1 := trivial
theorem leak_calls (c b) (m : Sim G) : Law.Calls c (Sim.leak b m) 1 := by
  cases b with
  | modP => trivial
  | modQ no y => simp only [Sim.leak]; cases m.s.stored[no]?; exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem verdict_calls (New a) (s : State G) : Law.Calls (fun _ => true) (verdict New a s) (1024 + tally s) :=
  Law.calls_mono (calls_verdict New a s) (Nat.le_add_right _ _)
theorem leaked_calls (a) (s : State G) : Law.Calls (fun _ => true) (leaked a s) (1024 + tally s) := by cases a <;> trivial
theorem seen_of {β W W' : Type} {P : β → Prop} (F : W' → β) (e : W' ↪ W) (h : ∀ r, P r → ∃ v, r = F v) : Nonempty ({r // P r} ↪ W) :=
  ⟨⟨fun r => e (h r.1 r.2).choose, fun r r' u => Subtype.ext ((h r.1 r.2).choose_spec.trans
    ((congrArg F (e.injective u)).trans (h r'.1 r'.2).choose_spec.symm))⟩⟩
end Moulin.Proof.Late
