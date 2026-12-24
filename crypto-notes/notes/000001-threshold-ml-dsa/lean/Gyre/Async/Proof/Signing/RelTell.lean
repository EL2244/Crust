import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Proof.Signing.StageInv
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σ' σf : State ℕ (V L)}

theorem Below.joined (h : Below σ σ') {s} (hs : σ.Joined s) : σ'.Joined s :=
  let ⟨j, sh, k⟩ := hs; ⟨j, sh, h.had k⟩
theorem prescribed_held {c : Ctx Fq (V L) ℕ} {s st pub} (hp : c.Prescribed .none σ s st pub) :
    σ.Had (.held (.deal s 1 pub.deal)) := by
  obtain ⟨h1, h2, -⟩ := hp
  obtain ⟨D, e⟩ := List.length_eq_one_iff.1 h1
  have := h2.1 0 D (by rw [e]; rfl)
  rwa [Pub.deal, e]
theorem prescribed_msg {c : Ctx Fq (V L) ℕ} {s r pub} (hp : c.Prescribed .none σ s (.w r) pub) :
    ∃ msg j, pub.msg = some msg ∧ σ.Had (.held (.msg s j msg)) := by
  have h := hp.2.1.2.1
  rw [if_pos (show (Step.w r).needs = some .msg from rfl)] at h
  refine ⟨pub.msgs.getLast h.1, _, List.getLast?_eq_some_getLast h.1, h.2 (pub.msgs.length - 1) _ ?_⟩
  rw [← List.getLast?_eq_getElem?]
  exact List.getLast?_eq_some_getLast h.1

end Gyre.Async.Base
