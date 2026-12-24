import MoulinMajority.Sealed.Proof.CoreFirst
import MoulinMajority.Sealed.Proof.CoreReply
import MoulinMajority.Sealed.Proof.CoreStop
import MoulinMajority.Sealed.Proof.CoreSign
import MoulinMajority.Sealed.Proof.CoreOnline
import MoulinMajority.Sealed.Proof.CorePlain
import MoulinMajority.Sealed.Proof.CoreTopJoin
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem all_steps (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run x m := by
  rcases x with c | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩⟩
  exacts [step_command hG sd h hi c, step_start hG sd h hi t s, step_copy hG sd h hi p', step_first hG sd h hi a b, step_reply hG sd h hi a b c d e,
    step_handed hG sd h hi a, step_stop hG sd h hi, step_sign hG sd h hi a b, step_online hG sd h hi a b c]
theorem toBooks : ToBooks := fun _ _ _ _ _ _ _ _ hG room hM => toBooks_of all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM
end MoulinMajority.Sealed.Core
