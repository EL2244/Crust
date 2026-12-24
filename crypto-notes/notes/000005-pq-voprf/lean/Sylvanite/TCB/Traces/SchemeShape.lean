import Meta.Instrument
import Sylvanite.TCB.Traces.Core
import Sylvanite.Gen.Scheme
/-! The traces of the lengths of a scheme. -/
open sylvanite_core
set_option maxHeartbeats 0
set_option maxRecDepth 100000
instrument scheme.known scheme.shape
