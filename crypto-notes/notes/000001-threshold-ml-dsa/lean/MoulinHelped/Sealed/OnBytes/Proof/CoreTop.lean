import MoulinHelped.Sealed.OnBytes.Proof.CoreFirst
import MoulinHelped.Sealed.OnBytes.Proof.CoreReply
import MoulinHelped.Sealed.OnBytes.Proof.CoreStop
import MoulinHelped.Sealed.OnBytes.Proof.CoreSign
import MoulinHelped.Sealed.OnBytes.Proof.CoreOnline
import MoulinHelped.Sealed.OnBytes.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.Proof.CoreFast
import MoulinHelped.Sealed.OnBytes.Proof.CoreSum
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopJoin
import MoulinHelped.Sealed.OnBytes.Proof.CoreSpoil
import MoulinHelped.Sealed.OnBytes.Proof.CoreFed
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem read_steps (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt)
    (n : ∀ p y, x ≠ .inr (.feed p y)) : w.Steps' i run x m := by
  rcases x with c | ⟨p, t, s, q⟩ | ⟨p, p'⟩ | ⟨p, ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | _ | a | _⟩ | ⟨p, y⟩
  exacts [(step_command hG sd h hi c).all, (step_start hG sd h hi t s q).all, (step_copy hG sd h hi p').all, (step_first hG sd h hi a b).all,
    (step_reply hG sd h hi a b c d e f).all, (step_handed hG sd h hi a).all, (step_stop hG sd h hi).all, (step_sign hG sd h hi a b).all,
    (step_online hG sd h hi a b c).all, step_fast hG sd h hi a b, step_sum hG sd h hi a b, (step_drop h hi).all, (step_spoil h hi a).all,
    (step_pass h hi).all, (n p y rfl).elim]
theorem all_steps (hG : G.Ok) (w : Both D) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) : w.StepsFed i run x m :=
  Both.steps_fed (fun x n => read_steps hG w m i run x sd h hi n) h f hi x
theorem toBooks : ToBooks := fun _ _ _ _ _ _ _ _ hG room hM => toBooks_of all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM
end MoulinHelped.Sealed.OnBytes.Core
