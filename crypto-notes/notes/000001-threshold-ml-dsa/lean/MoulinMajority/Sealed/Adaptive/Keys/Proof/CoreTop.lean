import MoulinMajority.Sealed.Adaptive.Keys.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreFirst
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreReply
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreStop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreSign
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreOnline
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreJoinBooks
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreFall
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
theorem all_steps [Bad] (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run x m := by
  rcases x with c | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, (⟨a, b⟩ | ⟨a, b, c, d, e⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩⟩
  exacts [step_command hG sd h hi c, step_start hG sd h hi t s, step_copy hG sd h hi p', step_first hG sd h hi a b, step_reply hG sd h hi a b c d e,
    step_handed hG sd h hi a, step_stop hG sd h hi, step_sign hG sd h hi a b, step_online hG sd h hi a b c, step_greet hG sd h hi a b c]
theorem toBooks : ToBooks := books_of (fun _ _ => all_steps) fun _ _ _ _ _ f => ⟨f.bears, f.step⟩
end MoulinMajority.Adaptive.Sealed.Keys.Core
