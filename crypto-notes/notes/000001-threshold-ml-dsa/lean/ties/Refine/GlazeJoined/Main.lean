import Refine.GlazeJoined.Statement
import Refine.GlazeJoined.Proof.Rules
import Refine.GlazeJoined.Proof.Complete
import Refine.GlazeJoined.Proof.Coordinator
import Refine.GlazeJoined.Proof.Install
import Refine.GlazeJoined.Proof.Chain
import Refine.GlazeJoined.Proof.Model
import Refine.GlazeJoined.Proof.Model.More
import Refine.GlazeJoined.Proof.Numbers
import Refine.GlazeJoined.Proof.Pool.Composed
import Refine.GlazeJoined.Witness.Pool
/-! # The theorems on the crate glaze-joined -/
namespace Refine.GlazeJoined.Main

theorem argues : Argues := ⟨forms, verifies, commits, proves, keyBlocks, laws_placed, lengths⟩
theorem complete : Complete := ⟨completes, keyCompletes⟩
theorem steering : Steering := ⟨rowsHold, steers, picks, installs, rotates⟩
theorem keyed : Keyed := ⟨lists, entries', deals, checks, loads, groups, inRange⟩
theorem pooling : Pooling := ⟨⟨Pooled.places, Pooled.meet, Pooled.requests, Pooled.pools⟩, Pooled.cancels⟩
theorem lattice : Lattice := ⟨Pooled.seats, Pooled.boxed, Pooled.expands⟩
theorem signing : Signing := ⟨nonces, signs, coordinates, chains⟩
theorem ruled : Ruled := ⟨once, spent, gates', adds, accepted⟩
theorem modelled : Modelled := ⟨Model.rows', Model.checks', Model.laws', Model.spreads', Model.mixes', Model.solves', Model.leaves', Model.steers',
  Pooled.asModel, Pooled.composed', Pooled.Witness.inGame, Numeric.sizes', Numeric.coin', Numeric.printed'⟩

end Refine.GlazeJoined.Main
