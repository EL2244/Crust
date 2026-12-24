import MoulinUnaided.Proof.Active.Top
import MoulinUnaided.Proof.Active.ChainTop
import MoulinUnaided.Proof.Active.EngineGuard
import MoulinUnaided.Proof.Active.EngineForgets
import MoulinUnaided.Proof.Active.Counts
import MoulinUnaided.Proof.Active.Ties
import MoulinUnaided.Proof.Active.Sides
import MoulinUnaided.Proof.Active.ChainCalls
import MoulinUnaided.Proof.Active.GameCalls
import MoulinUnaided.Proof.Active.ChainEncoded
import MoulinUnaided.JoinedReal.Main
import Common.Channels.Apart
/-! # The theorems on unaided Moulin with an active network in the exchange of keys -/
namespace MoulinUnaided
open Common.Channels

theorem crossed_keys : Crossed.Claim := Crossed.claim_of pair_keys
theorem crossed_counts : Crossed.Counts := Crossed.counts_of many_keys
theorem crossed_priced : Crossed.Priced := Crossed.priced_of crossed_counts
theorem crossed_solvers : Crossed.Solvers := Crossed.solvers
theorem crossed_encodes : Crossed.Encodes := Crossed.encodes many_keys
theorem crossed_numbers : Crossed.Numbers := Crossed.numbers
theorem engine_forgets : EngineWire.Forgets := EngineWire.forgets
theorem engine_apart_compiles : EngineWire.Apart.Compiles := EngineWire.Apart.compiles
theorem engine_apart_moves : EngineWire.Apart.SameMoves := EngineWire.Apart.sameMoves
theorem active_ties : Active.Ties := Active.ties engine_forgets named_readers
attribute [local irreducible] readGame in
theorem active_own_side : Active.OwnSide := Active.sides_fit named_readers engine_forgets
theorem active_to_scheme : Active.ToScheme := Active.toScheme crossed_keys named_readers engine_forgets apart_realizes
  (Active.onBoard Joined.noName apart_same_calls) (Active.asking apart_same_calls) engine_apart_compiles engine_gives joined_translates
theorem active_counts : Active.Counted := Active.counted apart_same_calls engine_apart_moves
theorem active_solvers : Active.Solvers := Active.solvers crossed_solvers
theorem active_secure : Active.Secure := Active.secure active_to_scheme active_counts (composes Moulin.IdealSigner.secure_classical)
theorem active_numbers : Active.Figure := Active.figure_of active_to_scheme active_counts (composes Moulin.IdealSigner.secure_classical)
  real_numbers crossed_priced crossed_numbers
theorem active_sizes : Active.Sizes := Active.sizes
end MoulinUnaided
