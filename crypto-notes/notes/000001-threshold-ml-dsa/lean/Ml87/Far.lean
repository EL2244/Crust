import Ml87.Nilas.Proof.Far
import Ml87.Nilas.Witness.Tests
/-! # Nilas at ML-DSA-87: figures for each count of classical calls, and broken forms that lose -/
namespace Ml87
theorem Far.atRows : Nilas.Far.AtRows := Nilas.Far.atRows
theorem Far.leakAtRows : Nilas.Far.LeakAtRows := Nilas.Far.leakAtRows
theorem Far.atRowsFew : Nilas.Far.AtRowsFew := Nilas.Far.atRowsFew
theorem keyAgainRefutes : ShortLived.Witness.KeyAgainRefutes := ShortLived.Witness.keyAgainRefutes
theorem openTwice : Nilas.Witness.OpenTwice := Nilas.Witness.openTwice
theorem signsVouches : Nilas.Witness.SignsVouches := Nilas.Witness.signsVouches
theorem testsAreNeeded : Nilas.Witness.TestsAreNeeded := Nilas.Witness.testsAreNeeded
end Ml87
