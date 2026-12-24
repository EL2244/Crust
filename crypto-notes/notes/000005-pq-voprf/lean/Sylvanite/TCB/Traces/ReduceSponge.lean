import Meta.Instrument
import Sylvanite.TCB.Traces.Reduce
import Sylvanite.Gen.Reduce.Sponge
/-! The traces of sponge.rs in code/reduce. -/
open sylvanite_reduce
set_option maxHeartbeats 0
set_option maxRecDepth 100000
instrument sponge.start sponge.probe sponge.back sponge.record sponge.extend
