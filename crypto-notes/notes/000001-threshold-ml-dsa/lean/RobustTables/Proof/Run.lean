import RobustTables.Proof.Run.Join
import RobustTables.Proof.Run.Numbers
import RobustTables.Proof.Run.Points
import RobustTables.Proof.Run.Tools
import RobustTables.Proof.Run.GoodStep
import RobustTables.Proof.Run.Fold
import RobustTables.Proof.Run.CheckMasks
import RobustTables.Proof.Run.CheckRare
import RobustTables.Proof.Run.Note
import RobustTables.Proof.Run.Count
import RobustTables.Proof.Run.Bare

/-! # The run for `u` on messages -/
namespace RobustTables
open Run

theorem runStep : RunStep := fun _ X Y _ _ C U N ε ν key α P test E h h' m fine ok least calls => by
  have tal : Tallied Y C U := by apply tallied
  have rd : Reads Y C U := by apply reads
  have good := goodStep_of Y C U tal
  have bare := bared_of Y C U good (by apply named) (by apply sums) tal (spanned Y C U) (masked Y C U)
  exact ⟨step_of (by apply toolsHop) (counts Y C U) (by apply foldTrue_of (noted X C) rd)
    (inner_of good (brokenFooled Y C U) (rare Y C U) bare) (by apply foldBlank_of (noted X C) rd (by apply drawnLaw)) ⟨⟨ε, fine⟩, ok, least⟩ N ν key P test E calls,
    (counts Y C U Unit α N key (fun z _ => (base ν (.fixed fun _ => 0) z (fun _ => none, fun _ => none, fun _ => none, ())).map (·.1, ())) P () h h' m calls).1⟩

end RobustTables
