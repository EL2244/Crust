import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CorePlain
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreFirst
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreReply
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreStop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreSign
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreOnline
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbers
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreJoin
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreSpoil
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreFed
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
theorem read_steps (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (n : ∀ p y, x ≠ .inr (.feed p y)) :
    w.Steps i run x m := by
  rcases x with c | ⟨p, t, s, q, ab⟩ | ⟨p, p'⟩ | ⟨p, (⟨a, b⟩ | ⟨a, b, c, d, e, f⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | _ | a | _) | ⟨a, b, c, d⟩⟩ | ⟨p, y⟩
  exacts [step_command hG sd h hi c, step_start hG sd h hi t s q ab, step_copy hG sd h hi p', step_first hG sd h hi a b, step_reply hG sd h hi a b c d e f,
    step_handed hG sd h hi a, step_stop hG sd h hi, step_sign hG sd h hi a b, step_online hG sd h hi a b c, step_drop h hi, step_spoil h hi a, step_pass h hi,
    step_greet hG sd h hi a b c d, (n p y rfl).elim]
theorem all_steps (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) : w.StepsFed i run x m :=
  Both.steps_fed (fun x n => read_steps hG w m i run x sd h hi n) h f hi x
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
