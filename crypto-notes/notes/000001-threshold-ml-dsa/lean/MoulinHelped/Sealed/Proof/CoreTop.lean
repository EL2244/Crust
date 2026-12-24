import MoulinHelped.Sealed.Proof.CoreFirst
import MoulinHelped.Sealed.Proof.CoreReply
import MoulinHelped.Sealed.Proof.CoreStop
import MoulinHelped.Sealed.Proof.CoreSign
import MoulinHelped.Sealed.Proof.CoreOnline
import MoulinHelped.Sealed.Proof.CorePlain
import MoulinHelped.Sealed.Proof.CoreFast
import MoulinHelped.Sealed.Proof.CoreSum
import MoulinHelped.Sealed.Proof.CoreTopJoin
noncomputable section
namespace MoulinHelped.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem all_steps (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps' i run x m := by
  rcases x with c | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩
  exacts [(step_command hG sd h hi c).all, (step_start hG sd h hi t s).all, (step_copy hG sd h hi p').all, (step_first hG sd h hi a b).all,
    (step_reply hG sd h hi a b c d e).all, (step_handed hG sd h hi a).all, (step_stop hG sd h hi).all, (step_sign hG sd h hi a b).all,
    (step_online hG sd h hi a b c).all, step_fast hG sd h hi a b, step_sum hG sd h hi a b]
theorem toBooks : ToBooks := fun _ _ _ _ _ _ _ _ hG room hM => toBooks_of all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM
end MoulinHelped.Sealed.Core
