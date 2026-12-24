import Refine.OgiveGame.Proof.Commit
import Refine.OgiveGame.Proof.Flags
import Refine.OgiveGame.Proof.Lists
import Refine.OgiveGame.Proof.Opens
import Refine.OgiveGame.Proof.Release
import Refine.OgiveGame.Proof.Score
/-! # All requests -/
namespace Refine.Ogive.Play
theorem Three.same : ∀ r, Three.Same r
  | .forget x => same_forget x | .close x => same_close x | .dropBlocks => same_dropBlocks | .commit b => same_commit b
  | .open b => same_open b | .take b => same_take b | .list .. => same_list _ _ _ _ _ _ _ | .help b => same_help b | .decline b => same_decline b
  | .score b => same_score b | .release b => Release.Three.same_release b | .reclaim b => Release.Three.same_reclaim b
  | .flags b => same_flags b | .call b => same_call b
theorem Pairs.same : ∀ r, Pairs.Same r
  | .forget x => same_forget x | .close x => same_close x | .dropBlocks => same_dropBlocks | .commit b => same_commit b
  | .open b => same_open b | .take b => same_take b | .list .. => same_list _ _ _ _ _ _ _ | .help b => same_help b | .decline b => same_decline b
  | .score b => same_score b | .release b => same_release b | .reclaim b => same_reclaim b
  | .flags b => same_flags b | .call b => Release.Pairs.same_call b
end Refine.Ogive.Play
