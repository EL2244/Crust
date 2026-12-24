import Refine.QuorumLock.Proof.Game
import Refine.QuorumLock.Proof.Stored
import Refine.QuorumLock.Proof.Tables

/-! # The Rust crate computes the model of the quorum lock: top theorems -/

namespace Refine.QuorumLock

theorem params_refine : ParamsRefine := params_refine'
theorem deal_refines : DealRefines := deal_refines'
theorem store_refines : StoreRefines := store_refines'
theorem stored_refines : StoredRefines := stored_refines'
theorem check_guards : Moved := moved
theorem lock_refines : LockRefines := lock_refines'
theorem share_mixes : ShareMixes := share_mixes'
theorem lock_is_step : LockIsStep := lock_is_step'
theorem tables_play : TablesPlay := tables_play'
theorem code_hides : CodeHides := code_hides'
theorem public_hides : PublicHides := public_hides'
theorem dealer_draws : DealerDraws := dealer_draws'
theorem search_is_run : SearchIsRun := search_is_run'
theorem vote_refines : VoteRefines := vote_refines'
theorem lists_exist : ListsExist := lists_exist'
theorem parts_refine : PartsRefine := parts_refine'
theorem open_refines : OpenRefines := open_refines'
theorem open_is_safe : OpenIsSafe := open_is_safe'
theorem quorum_opens : LocksOpen := quorum_opens'
theorem hashes_refine : HashesRefine := hashes_refine'
theorem samplers_refine : SamplersRefine := samplers_refine'
theorem real_plays : RealPlays := real_plays'

end Refine.QuorumLock
