import Glaze.Game.Statement.RimeKeysRuns
import Glaze.Game.Statement.PinnedKeys
/-! # Glaze under Rime's key generation: the game is pinned

The claims of `Statement/PinnedKeys` for the game of `RimeKeys.Unforged` and `ClosedKeys`. Signatures are ideal here, so no network wins without a run, and the win is read in each state instead. -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical RimeKeys
open Finset hiding image

/-- **The game.** Under data that all parties signed, the win is the stock verifier's verdict on a message that no honest party approved under these data. -/
def Rime : Prop := ∀ (Γ : Setting) tests runs (n : Numbers) Qr, let M := model₇ Γ tests True runs n.Qa n.Qs Qr
  (∀ C A, RimeKeys.generated C n Qr tests runs A = (world₃ Γ).Pr (aside Ora₇.law (M.game C RimeKeys.forged A))) ∧
  (∀ (g : Config (scheme₇ Γ tests)) x m σ, (∀ l, .inr x ∈ g.shared.signed l) → RimeKeys.forged (x, m, σ) g =
    (· ∧ ∀ i run S, ¬ g.log.Started i run (.sign ⟨⟨x.k.pk, Γ.ρ.T, univ, 0⟩, S, m, x⟩)) <$> accepts (fun b => call (R := Hashes₇ Γ) (.inl (.inl b))) 55 x.k.pk m σ) ∧
  Lets M (fun | .session x y => some (x, y.1) | _ => none) runs n.Qa n.Qs Qr ∧
  ∀ f l, Counted₇ (Γ := Γ) (tests := tests) n (fun _ => making f l) ↔
    l.countP (· matches .oracle _ | .ideal _ (.key ..)) ≤ n.q ∧ l.countP (· matches .step .. | .ideal _ (.coins ..)) ≤ n.qM

end Glaze.Game.Pinned
