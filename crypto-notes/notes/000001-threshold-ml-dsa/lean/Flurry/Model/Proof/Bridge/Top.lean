import Flurry.Model.Proof.BridgeRows
import Flurry.Model.Proof.BridgeValues
import Flurry.Model.Proof.Bridge.Carries
import Flurry.Model.Proof.Bridge.Run
import Flurry.Model.Proof.Bridge.Laws
import Flurry.Model.Proof.Bridge.Counts
import Flurry.Model.Proof.Bridge.Rare
/-! # The bound of the game carries over to the model's steps

The files of this folder prove Rare, Counts and Laws. They prove CarriesAt (Run) from Starts and the claims on steps, which are premises, and Carries from
CarriesAt. Secure follows from Carries. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Finset Function
variable {W : Scene}

theorem secure_of (_ : W.Ok) (b : Strong.IdealBound) (hc : Carries W) (hn : Counts W) (hm : Met W) : Secure W := by
  intro lh w ℬ qS qD v r hA hF
  exact (hc lh w ℬ qS qD v hA).trans (add_le_add (b W.G _ _ _ hm.1 hm.2.1 w (lift lh ℬ) _ qD v _
    ((hn lh w ℬ qS qD v r).1 hA) ((hn lh w ℬ qS qD v r).2 hF)) le_rfl)

end Flurry.Model.Bridge
