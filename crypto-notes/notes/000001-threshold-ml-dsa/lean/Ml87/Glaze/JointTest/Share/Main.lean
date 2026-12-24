import Ml87.Glaze.JointTest.Proof.Share.Join
import Ml87.Glaze.JointTest.Proof.Share.Remainder
import Ml87.Glaze.JointTest.Proof.Share.Rests
-- A copy of `JointTest.Share.Main`, cut to what is used here, with no constant changed. It reads a changed constant through its imports.
/-! # The share of admissible challenges: the theorem -/
namespace JointTest
theorem share : Share := Share.share_of (Share.remainder Share.counts) Share.rests
end JointTest
