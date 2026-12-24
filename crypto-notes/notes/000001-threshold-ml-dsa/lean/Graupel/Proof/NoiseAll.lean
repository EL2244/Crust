import Graupel.Proof.NoiseMoveMet
import Graupel.Proof.NoiseSplitWitSwitch
import Graupel.Proof.NoiseWitRun
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.UpPadSpec
import Graupel.Statement.Reductions.Imitate
namespace Graupel.Proof.Noise

theorem Wit.lifts : Wit.Lifted := Wit.lifted Moves.completes (Splits.switches Moves.digits_held)
end Graupel.Proof.Noise
