import Ogive.Proof.Three.CoreTop
import Ogive.Proof.Three.CoreList
import Ogive.Proof.Three.CoreOpen
import Ogive.Proof.Three.CoreBlocksCommit
import Ogive.Proof.Three.CoreBlocksEnd
import Ogive.Proof.Three.CoreScoreRelease
/-! # The last game is the core under the vault -/
namespace Ogive.Three.Proof
open CoreTie

theorem ties (tidy : Tidies) (mix : Mixes) : Ties := ties_of tidy mix (fun _ op => by
  cases op
  exacts [tie_ora _, tie_deal _, tie_toss _ _ _ _, tie_commit _ _ _ _, tie_open _ _ _ _ _ _, tie_take _ _ _ _ _, tie_name _ _, tie_list _ _ _,
    tie_coin _ _ _, tie_score _ _ _, tie_release _ _ _ _, tie_shows _ _ _])
  tieEnd
end Ogive.Three.Proof
