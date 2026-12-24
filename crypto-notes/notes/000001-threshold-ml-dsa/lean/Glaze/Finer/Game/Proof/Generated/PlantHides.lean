import Glaze.Finer.Game.Proof.Generated.PlantHidesPlain
import Glaze.Finer.Game.Proof.Generated.PlantHidesDeal
import Glaze.Finer.Game.Proof.Generated.PlantHidesDigests
import Glaze.Finer.Game.Proof.Generated.PlantHidesOpen
import Glaze.Finer.Game.Proof.Generated.PlantHidesCommit
import Glaze.Finer.Game.Proof.Generated.PlantHidesRun
-- A copy of `Glaze.Game.Proof.Generated.PlantHides` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

/-- **From level 2 to level 3.** Points that name a seed or a noise key which `C` lacks may lie in tables apart. -/
theorem _root_.Glaze.Game.Generated.Plant.hides : Hides := hides_of fun _ _ _ _ _ _ f y => by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact (follows_hash z).step
  · exact step_ora z
  · exact (follows_ask c x).step
  · cases x with
    | ora z => exact (follows_act_ora i run z).step
    | toss => exact (follows_toss i run).step
    | deal v => exact step_deal i run v
    | digests v => exact (follows_digests i run v).step
    | coin v => exact (follows_coin i run v).step
    | commit t salt M => exact step_commit f i run t salt M
    | «open» t => exact (follows_open i run t).step
    | _ => exact (follows_coded i run _ (by trivial)).step

end Glaze.Game.Generated.Plant.Hiding
