import Glaze.Game.OnCalls.Main
import Glaze.Game.Bytes.Witness
import MoulinUnaided.Bytes.Tested.Witness
/-! # An honest run signs behind the test of forms -/
noncomputable section
namespace Glaze.Game.OnCalls.Witness
open Common hiding Vec
open Common.Threshold OnEngine OnWire OnWire.Witness
open MoulinUnaided.EngineWire.Bytes

/-- **Glaze signs behind the test** with a positive chance, on each row, under a format that skips fields and under any PRF, hash and encoding. -/
def Signs : Prop := Played fun Γ R Φ n Qr r J => ∀ last, let M := model₃ Γ n.Qa n.Qs Qr
  0 < chance (rules r) ((signing (P := glaze Γ) M ∅ R J).after layout) (behind (listing _).writing (network (P := glaze Γ) (M := M) J Φ last fun y =>
    (·.getD (OnEngine.Witness.blank y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := (signing (P := glaze Γ) M ∅ R J).face) (.inl y))))

theorem signs : Signs := fun Γ R Φ n Qr r J a b c d e f g last => by
  refine (OnWire.Witness.signs Γ R Φ n Qr r J a b c d e f g last).trans_eq (congrArg _ (funext fun x => ?_))
  have met := speaks_iff.1 (Glaze.Game.Bytes.met Γ R Φ n Qr r J a b c d e f g last x)
  rw [← (Tested.listed _ _ Φ).1] at met
  exact (((Tested.tests _ _ Φ _ _ _).1 _ x).2.1 (speaks_iff.2 met)).symm
end Glaze.Game.OnCalls.Witness
