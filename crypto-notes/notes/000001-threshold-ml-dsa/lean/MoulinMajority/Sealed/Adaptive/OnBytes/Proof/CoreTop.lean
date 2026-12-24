import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFirst
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreReply
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSign
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnline
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTopJoin
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSpoil
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFed
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFall
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem read_steps [Bad] (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt)
    (n : ∀ p y, x ≠ .inr (.feed p y)) : w.Steps i run x m := by
  rcases x with c | ⟨p, t, s, q⟩ | ⟨p, p'⟩ | ⟨p, ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | _ | a | _⟩ | ⟨p, y⟩
  exacts [step_command hG sd h hi c, step_start hG sd h hi t s q, step_copy hG sd h hi p', step_first hG sd h hi a b, step_reply hG sd h hi a b c d e f,
    step_handed hG sd h hi a, step_stop hG sd h hi, step_sign hG sd h hi a b, step_online hG sd h hi a b c, step_drop h hi, step_spoil h hi a,
    step_pass h hi, (n p y rfl).elim]
theorem all_steps [Bad] (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) : w.StepsFed i run x m :=
  Both.steps_fed (fun x n => read_steps hG w m i run x sd h hi n) h f hi x
theorem toBooks : ToBooks := fun _ _ _ _ _ _ _ hG room =>
  ⟨fun _ hM => books_wide judged_lost (fun o f _ _ _ ok J e c => last_step' ok o f J e c) all_steps (fun _ _ _ f => ⟨f.bears, f.step⟩) hG room hM,
    fun _ hM => books_wide sighted_lost (fun o a _ _ _ _ J e c => sighted_ends o a J e c) all_steps (fun _ _ _ f => ⟨f.bears, f.step⟩) hG room hM⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
