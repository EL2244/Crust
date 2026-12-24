import Ogive.Proof.Attempt.Cells
import Ogive.Proof.Attempt.Ends
import Ogive.Proof.Attempt.Frame
import Ogive.Proof.Attempt.Fresh
import Ogive.Proof.Attempt.GridDraw
import Ogive.Proof.Attempt.Grids
import Ogive.Proof.Attempt.Joint
import Ogive.Proof.Attempt.Kits
import Ogive.Proof.Attempt.Local
import Ogive.Proof.Attempt.PairsStakes
import Ogive.Proof.Attempt.Short
import Ogive.Proof.Attempt.Stakes
import Ogive.Proof.Attempt.Tilt
import Ogive.Proof.Attempt.Weights
/-! # One attempt: the steps together -/
namespace Ogive

theorem joints : Joints := joints_of points nonceMass
theorem Three.oneAttempt : Three.OneAttempt := oneAttempt_of points tilts joints shorts kits ditherMean weights
theorem Three.streams : Three.Streams := streams_of joints shorts shapes sums
theorem Three.locals : Three.Locals := locals_of oneAttempt joints shorts moves shapes weights gridDraws
theorem Three.sounds : Three.Sounds :=
  sounds_of shapes weights (stakes_of Core.frames shapes cells locals streams weights sums) (ends_of shapes streams weights)
theorem Pairs.sounds : Pairs.Sounds := sounds_of grids signs (stakes_of Core.frames splits gridDraws grids) ends nears
end Ogive
