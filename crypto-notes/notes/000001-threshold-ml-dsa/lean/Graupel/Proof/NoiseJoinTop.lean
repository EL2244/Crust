import Graupel.Proof.NoiseJoinMain
import Graupel.Proof.NoiseLawMain
import Graupel.Proof.NoiseMoveMain
import Graupel.Proof.NoiseMoveTwice
import Graupel.Proof.NoiseRingFrame
import Graupel.Proof.NoiseRingMain
import Graupel.Proof.NoiseSplitMain
namespace Graupel.Proof.Noise.Join

theorem rules : Rules := Law.rules ring_held
theorem reads : Reads := RingMain.reads (Law.bounds ring_held)
theorem carried : Carried := Moves.carried_of ring_held rules
theorem twice : Twice := Moves.twice_of ring_held
theorem trace : Trace := Walk.Main.trace ring_held dual_held
theorem kept : Keeps := keeps reads.2.2 carried twice trace.2.2.2.2.2
end Graupel.Proof.Noise.Join
