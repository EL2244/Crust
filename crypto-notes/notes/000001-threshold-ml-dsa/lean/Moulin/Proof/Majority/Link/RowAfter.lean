import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Check
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer.Maj
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Layouts (Open Small asks serve_calls yields_serve)
open Moulin.Engine (Top)
open Shared.Gauss.Core (calls_map calls_if)
open Quantum (Yields yields_bind)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem open_face : Open (face G) Ask.isOra := by
  refine ⟨fun y h => ?_, fun e n h v x => ?_⟩
  · cases y <;> first | exact ⟨_, rfl⟩ | cases h
  · rcases x with _ | _
    · exact ⟨h _ nofun, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
def moving : Low G → Bool | .pass (.up ⟨.look, _⟩) => false | .pass _ => true | _ => false
theorem takes_moves (β K r j y L P log) : Law.Calls moving (takes (G := G) β K r j y L P log) 1 := by
  have go {γ : Type} {y : Item G} {f : PadLayer.Reply (net r j y) → Prog (Low G) Low.Reply γ} (h : ∀ m, Law.Calls moving (f m) 0) :
      Law.Calls moving ((call (Low.pass (net r j y)) : Prog (Low G) Low.Reply _) >>= f) 1 := ⟨le_rfl, h⟩
  unfold takes
  dsimp only
  split
  · exact go fun _ => calls_if ⟨le_rfl, fun _ => trivial⟩ trivial
  · exact go fun _ => calls_if ⟨le_rfl, fun _ => trivial⟩ trivial
  · refine calls_if (go fun m => ?_) trivial
    split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact calls_if ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
end MoulinUnaided.Whole.CheckLayer.Maj
