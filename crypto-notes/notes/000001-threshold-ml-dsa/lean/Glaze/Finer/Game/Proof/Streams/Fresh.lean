import Glaze.Finer.Game.Proof.Streams.Steps
import Glaze.Finer.Game.Proof.Streams.PoolOne
import Glaze.Finer.Game.Proof.Streams.Commit
import Glaze.Finer.Game.Proof.Streams.Score
import Glaze.Finer.Game.Proof.Streams.Stays
import Glaze.Finer.Game.Proof.Streams.Game
-- A copy of `Glaze.Game.Proof.Streams.Fresh` for cells of 11 bits and more signers.
/-! # Streams cost only the guesses of their seeds -/
noncomputable section
namespace Glaze.Game.Streams
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws}

theorem matches_all (fair : N.Fair) (g bad i os run x) : Matches N g bad i os run x := by
  rcases x with x | x
  · exact matches_soft fun _ => .map (.call (only_control (by trivial) _))
  cases x with
  | pool1 => exact matches_pool1 _ _ _
  | pool5 => exact matches_pool5 _ _
  | commit => exact matches_commit fair _ _
  | score => exact matches_score _ _ _
  | prove => exact matches_prove _ _ _ _
  | pool7 => exact matches_soft fun _ => .bind (only_pool nofun) fun _ => .map (.call (only_control (by trivial) _))
  | reveal | answer => exact matches_soft fun _ => .map (.call (only_control (by trivial) _))
  | pool2 | pool3 | pool4 | pool6 => exact matches_soft fun _ => only_pool nofun
theorem fresh : Fresh := fresh_of (fun _ _ _ => matches_all) fun _ _ => stays
theorem alike : Alike := alike_of (fun _ _ _ => matches_all) fun _ _ => stays

end Glaze.Game.Streams
