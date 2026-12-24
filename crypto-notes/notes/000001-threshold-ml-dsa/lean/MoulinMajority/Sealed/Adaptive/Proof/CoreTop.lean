import MoulinMajority.Sealed.Adaptive.Proof.CoreFirst
import MoulinMajority.Sealed.Adaptive.Proof.CoreReply
import MoulinMajority.Sealed.Adaptive.Proof.CoreStop
import MoulinMajority.Sealed.Adaptive.Proof.CoreSign
import MoulinMajority.Sealed.Adaptive.Proof.CoreOnline
import MoulinMajority.Sealed.Adaptive.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.Proof.CoreTopJoin
import MoulinMajority.Sealed.Adaptive.Proof.CoreFall
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem all_steps [Bad] (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run x m := by
  rcases x with c | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩⟩
  exacts [step_command hG sd h hi c, step_start hG sd h hi t s, step_copy hG sd h hi p', step_first hG sd h hi a b, step_reply hG sd h hi a b c d e,
    step_handed hG sd h hi a, step_stop hG sd h hi, step_sign hG sd h hi a b, step_online hG sd h hi a b c]
theorem toBooks : ToBooks := fun _ _ _ _ _ _ _ hG room =>
  ⟨fun _ hM => books_wide judged_lost (fun o f _ _ _ ok J e c => last_step' ok o f J e c) all_steps (fun _ _ _ f => ⟨f.bears, f.step⟩) hG room hM,
    fun _ hM => books_wide sighted_lost (fun o a _ _ _ _ J e c => sighted_ends o a J e c) all_steps (fun _ _ _ f => ⟨f.bears, f.step⟩) hG room hM⟩
end MoulinMajority.Adaptive.Sealed.Core
