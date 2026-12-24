import Glaze.Finer.Game.Statement.Streams
import Glaze.Finer.Game.Statement.Pinned
-- A copy of `Glaze.Game.Statement.PinnedStreams` for cells of 11 bits and more signers.
/-! # Glaze on streams: the game is pinned -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Pins Classical
open Finset hiding image

/-- **The game of `Streams.Secure` and `Streams.Closed`**, as `AllParts`. -/
def OnStreams : Prop := ∀ (Γ : Setting) (P : Routine _ Γ.R) (N : Tapes P.draws) oneKey (n : Numbers) Qr, let M d := Streams.seededModel N oneKey d n Qr
  let hash d (y : Bytes) : Prog (Streams.protocol N oneKey d).O (Streams.protocol N oneKey d).RO Out := call (R := (Streams.protocol N oneKey d).RO) (.inl (.inl (.inl y)))
  (∀ d, Wins (M d) (hash d) ∧ Serves (M d) (·.1) n.Qa n.Qs Qr) ∧
  ∀ C R (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r i x m' m, #C < Γ.ρ.T → i ∉ C →
    OnWire.forgery r (lifted (M := M 0) (Φ := Φ) (probe (hash 0) i x m' m)) = if Room n.Qa n.Qs Qr (fun _ => 0) x.1 ∧ m' ≠ m then 1 else 0

end Glaze.Game.Pinned
