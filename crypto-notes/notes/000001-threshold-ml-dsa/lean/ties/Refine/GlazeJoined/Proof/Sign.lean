import Refine.GlazeJoined.Proof.Sign.Top
import Refine.GlazeJoined.Proof.Rules.Once
import Refine.GlazeJoined.Proof.Verify
import Refine.GlazeJoined.Proof.Prove
import Refine.GlazeJoined.Proof.Rows
import Refine.GlazeJoined.Proof.Rotation
import Refine.GlazeJoined.Proof.Nonce
/-! # The signer -/
namespace Refine.GlazeJoined

theorem signs : Signs := Sign.signs_of ⟨rotates, nonces, rowsHold, verifies, proves, lengths⟩
theorem once : Once := Rules.once_of signs

end Refine.GlazeJoined
