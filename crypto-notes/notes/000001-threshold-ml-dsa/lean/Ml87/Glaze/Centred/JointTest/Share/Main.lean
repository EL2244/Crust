import Ml87.Glaze.Centred.JointTest.Proof.Share.Join
import Ml87.Glaze.Centred.JointTest.Proof.Share.Remainder
import Ml87.Glaze.Centred.JointTest.Proof.Share.Rests
-- A copy of `Glaze.Centred.JointTest.Share.Main` at the constants of ML-DSA-87.
/-! # The share of admissible challenges: the theorem -/
namespace JointTest
theorem share : Share := Share.share_of (Share.remainder Share.counts) Share.rests
end JointTest
