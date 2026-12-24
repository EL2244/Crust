import MoulinHelped.Sealed.Keys.Proof.CorePlain
import MoulinHelped.Sealed.Keys.Proof.CoreFirst
import MoulinHelped.Sealed.Keys.Proof.CoreReply
import MoulinHelped.Sealed.Keys.Proof.CoreStop
import MoulinHelped.Sealed.Keys.Proof.CoreSign
import MoulinHelped.Sealed.Keys.Proof.CoreOnline
import MoulinHelped.Sealed.Keys.Proof.CoreFast
import MoulinHelped.Sealed.Keys.Proof.CoreSum
import MoulinHelped.Sealed.Keys.Proof.CoreNumbers
import MoulinHelped.Sealed.Keys.Proof.CoreJoin
noncomputable section
namespace MoulinHelped.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
theorem all_steps (hG : G.Ok) (w : Both W) (m i run x) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps' i run x m := by
  rcases x with c | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, (⟨a, b⟩ | ⟨a, b, c, d, e⟩ | a | _ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b, c⟩⟩
  exacts [(step_command hG sd h hi c).all, (step_start hG sd h hi t s).all, (step_copy hG sd h hi p').all, (step_first hG sd h hi a b).all,
    (step_reply hG sd h hi a b c d e).all, (step_handed hG sd h hi a).all, (step_stop hG sd h hi).all, (step_sign hG sd h hi a b).all,
    (step_online hG sd h hi a b c).all, step_fast hG sd h hi a b, step_sum hG sd h hi a b, (step_greet hG sd h hi a b c).all]
theorem books_by {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (Approvals.pubs w.z)) w.z.2) true)
    (same : ∀ d σ d' σ', Numbers.Paired d σ d' σ' → ∀ f,
      ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2)
    {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (veiled G).chance ((worldBy W fin).run A) ≤ (lazilyBy G ver false).chance ((booksBy W pick).run A) :=
  (coded_by (fun _ _ => all_steps) (fun _ _ _ _ h => h.less) lost ends room hM).trans ((Numbers.renumbers same _).trans_eq (books_through A))
theorem toBooks : ToBooks := fun G W A M room hM => books_by (fun o f s d => by
    obtain ⟨v, -, e⟩ := judged_at o s.log f
    rw [e]; exact PMF.pure_apply_of_ne _ _ fun u => d (of_decide_eq_true u.symm).2.2.2)
  (fun o f _ _ J => last_step room.1 o f J) (fun _ _ _ _ h => Numbers.same_forged h) room hM
end MoulinHelped.Sealed.Keys.Core
