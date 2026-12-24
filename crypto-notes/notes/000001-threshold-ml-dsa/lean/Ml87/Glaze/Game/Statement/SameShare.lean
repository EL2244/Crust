import Ml87.Glaze.Game.Statement.Untested
import Ml87.Glaze.Game.Statement.Signing
-- `Glaze/Game/Statement`, for ML-DSA-65, has no counterpart of this file.
/-! # Glaze: one share of admissible challenges

`Statement/Signing` and `Statement/Untested` each define the chance that a uniform answer of the hash gives an admissible challenge. This claim joins `Steers` to `SteersOften`. -/
namespace Glaze.Game

/-- **The two definitions give one number.** -/
def SameShare : Prop := fitShare = Untested.admissible

end Glaze.Game
