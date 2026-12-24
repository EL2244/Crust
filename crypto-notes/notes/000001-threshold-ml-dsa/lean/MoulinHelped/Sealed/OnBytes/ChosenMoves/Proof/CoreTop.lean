import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFirst
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReply
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreStop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSign
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnline
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFast
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSum
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbers
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoin
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSpoil
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFed
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
theorem read_steps (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (n : ∀ p y, x ≠ .inr (.feed p y)) :
    w.Steps' i run x m := by
  rcases x with c | ⟨p, t, s, q, ab⟩ | ⟨p, p'⟩ | ⟨p, (⟨a, b⟩ | ⟨a, b, c, d, e, f⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | _ | a | _) | ⟨a, b, c, d⟩⟩ | ⟨p, y⟩
  exacts [(step_command hG sd h hi c).all, (step_start hG sd h hi t s q ab).all, (step_copy hG sd h hi p').all, (step_first hG sd h hi a b).all,
    (step_reply hG sd h hi a b c d e f).all, (step_handed hG sd h hi a).all, (step_stop hG sd h hi).all, (step_sign hG sd h hi a b).all,
    (step_online hG sd h hi a b c).all, step_fast hG sd h hi a b, step_sum hG sd h hi a b, (step_drop h hi).all, (step_spoil h hi a).all, (step_pass h hi).all,
    (step_greet hG sd h hi a b c d).all, (n p y rfl).elim]
theorem all_steps (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) : w.StepsFed i run x m :=
  Both.steps_fed (fun x n => read_steps hG w m i run x sd h hi n) h f hi x
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
