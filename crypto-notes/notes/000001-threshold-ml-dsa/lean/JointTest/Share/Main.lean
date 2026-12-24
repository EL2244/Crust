import JointTest.Proof.Share.Join
import JointTest.Proof.Share.Remainder
import JointTest.Proof.Share.Rests
/-! # The share of admissible challenges: the theorem -/
namespace JointTest
theorem share : Share := Share.share_of (Share.remainder Share.counts) Share.rests
end JointTest
