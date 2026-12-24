import Glaze.Centred.JointTest.Proof.Share.Join
import Glaze.Centred.JointTest.Proof.Share.Remainder
import Glaze.Centred.JointTest.Proof.Share.Rests
-- A copy of `JointTest.Share.Main` for lists of rows, files and three widths.
/-! # The share of admissible challenges: the theorem -/
namespace JointTest
theorem share : Share := Share.share_of (Share.remainder Share.counts) Share.rests
end JointTest
