import Refine.RimeWider.Proof.Session.Cancels
import Refine.RimeWider.Proof.Session.Commit
import Refine.RimeWider.Proof.Session.Flag
import Refine.RimeWider.Proof.Session.Respond
import Refine.RimeWider.Proof.Session.Reveal
/-! # A party in a session -/
namespace Refine.RimeWider
open rime_wider

theorem partyClaims [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {R : Links} (e₁ : R.committed = IsCommitted)
    (e₂ : R.revealed = IsRevealed) (e₃ : R.flagged = IsFlagged) {x : party.Signer} {a : Signer} (h : IsSigner φ x a) :
    PartyClaims φ R x a where
  commit := e₁ ▸ Session.commit_spec hX h.toIsKeyed
  reveal := e₁ ▸ e₂ ▸ fun u c b ctx msg hu hf =>
    Session.reveal_spec hX h.toIsKeyed u c b ctx msg hu hf fun s _ => Session.serves_eq h.toIsDrawn s
  flag := e₂ ▸ e₃ ▸ fun u r b hu hf => Session.flag_spec hX h.toIsKeyed u r b hu hf (Session.serves_eq h.toIsDrawn _)
    fun hq hi => ⟨h.checked _ hq hi, share_spec h.toIsKept _ (hu.set.1 ▸ ⟨hq, hi⟩)⟩
  respond := e₃ ▸ Session.respond_spec hX h.toIsKeyed
theorem cancels : Cancels := Session.cancels
end Refine.RimeWider
