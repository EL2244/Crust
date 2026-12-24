import Glaze.Finer.JointTest.Proof.Share.Join
import Glaze.Finer.JointTest.Proof.Share.Remainder
import Glaze.Finer.JointTest.Proof.Share.Rests
-- A copy of `JointTest.Share.Main` for cells of 11 bits and more signers.
/-! # The share of admissible challenges: the theorem -/
namespace JointTest
theorem share : Share := Share.share_of (Share.remainder Share.counts) Share.rests
end JointTest
