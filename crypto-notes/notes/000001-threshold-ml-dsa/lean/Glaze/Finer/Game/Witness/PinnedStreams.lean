import Glaze.Finer.Game.Statement.PinnedStreams
import Glaze.Finer.Game.Witness.Pinned
-- A copy of `Glaze.Game.Witness.PinnedStreams` for cells of 11 bits and more signers.
/-! # Glaze on streams: the game is pinned -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Pins Classical
open Finset hiding image

theorem onStreams : OnStreams := fun Γ P N oneKey n Qr => by
  intro M hash
  have hh d : Tabled (ro (Streams.protocol N oneKey d).ν) (hash d) fun T b => T (.inl (.inl (.inl b))) := fun b T =>
    (tabled_ro _ (Sum.inl (.inl (.inl b))) T).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩
  have won d : Wins (M d) (hash d) := wins ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl
  refine ⟨fun d => ⟨won d, fun w i run => ⟨fun _ => trivial, fun x room => ?_⟩⟩,
    fun C R Φ r i x m' m few hi => ((onMessages Γ _ (M 0) C R Φ).1 r _ fun _ => probing_within (fun _ => rfl) fun _ _ _ => rfl).trans
      (pr_sure _ fun t => sure_probe (won 0) (hh 0) few hi (fun _ _ => trivial) (fun pub => first₃ (i := i) (run := 1) (((quiet_start.map fun j => ⟨j, rfl⟩).map fun j => ⟨j, rfl⟩).map fun j => ⟨j, rfl⟩)) ?_)⟩
  · refine (serves₃ _ i run).2 x (cast (congrArg (Room _ _ _ · _) (funext fun f => ?_)) room)
    simp only [asked, Draws.log, sameLog, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => by rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl)
  · refine sure_via.2 (sure_map.2 (sure_bind.2 (sure_pure.2 (sure_true.bind fun A _ _ => sure_pure.2 ?_))))
    exact (congrArg (image A) (by simp [Deal.secret])).trans (image_zero _)

end Glaze.Game.Pinned
