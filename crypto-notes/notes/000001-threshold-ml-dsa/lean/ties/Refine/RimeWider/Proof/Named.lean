import Refine.RimeWider.Proof.Named.Front
import Refine.RimeWider.Proof.Named.Party
import Refine.RimeWider.Proof.Named.Run
/-! # The calls that a host makes -/
namespace Refine.RimeWider
open rime_wider
open Ends (bind_ok)

theorem namedClaims [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {R : Links} (e₀ : R.group = IsGroup φ) (e₁ : R.committed = IsCommitted)
    (e₂ : R.revealed = IsRevealed) (e₃ : R.flagged = IsFlagged) (e₄ : R.limited = IsLimited φ) (e₅ : R.signer = IsSigner φ)
    (e₆ : R.run = IsRun φ) (e₇ : R.desk = IsDesk) : NamedClaims φ R where
  signer x a h := by
    rw [e₅] at h
    have P := partyClaims hX e₁ e₂ e₃ h
    exact Heads.headClaims hX e₁ e₂ e₃ h.toIsKeyed (e₁ ▸ e₂ ▸ P.reveal) (fun _ _ _ _ _ k => k) (e₂ ▸ e₃ ▸ P.flag) (fun _ _ _ k => k)
      fun s => by simpa using Session.serves_eq h.toIsDrawn s
  limited Λ x a h := by
    rw [e₄] at h
    refine Heads.headClaims hX e₁ e₂ e₃ h.toIsKeyed (Measured.reveal_spec h.toIsListed hX) (fun _ _ _ _ _ k => ?_)
      (Measured.flag_spec h hX) (fun _ _ _ k => ?_) fun s => by convert Measured.serves_eq h.toIsListed s
    · iterate 3 obtain ⟨_, -, k⟩ := bind_ok k
      exact k
    · obtain ⟨_, -, k⟩ := bind_ok k
      exact k
  run x u b h hb := Heads.on_reply_spec hX (e₆ ▸ h) e₆ e₅ hb b
  front y g h := Heads.frontClaims hX (e₀ ▸ h) e₇
end Refine.RimeWider
