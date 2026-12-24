import Ml87.Glaze.Game.Witness.WireSigns
import Ml87.Glaze.MoulinUnaided.Bytes.Played
/-! # A network that signs and speaks in form -/
noncomputable section
namespace Glaze.Game.OnWire.Bytes
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open MoulinUnaided.EngineWire.Bytes (Speaks skipping)

/-- **The network that signs in `Witness.Signs` speaks in form**, under a writing that skips fields. -/
def Met : Prop := Witness.Played fun Γ R Φ n Qr _ J => ∀ last x, let M := model₃ Γ n.Qa n.Qs Qr
  Speaks (skipping _) (Witness.network (P := glaze Γ) (M := M) J Φ last (fun y => (·.getD (OnEngine.Witness.blank y)) <$>
    call (MoulinUnaided.EngineWire.Move.base (F := (Witness.signing (P := glaze Γ) M ∅ R J).face) (.inl y))) x) .empty
end Glaze.Game.OnWire.Bytes

theorem Ml87.Glaze.Bytes.met : Glaze.Game.OnWire.Bytes.Met := by
  intro Γ R Φ n Qr r J _ _ _ _ _ _ _ _ last x M
  unfold Glaze.Game.OnWire.Witness.network
  exact MoulinUnaided.EngineWire.Bytes.relay_then ((MoulinUnaided.EngineWire.Bytes.safe_true _).via fun _ _ => ⟨trivial, fun _ => trivial⟩)
