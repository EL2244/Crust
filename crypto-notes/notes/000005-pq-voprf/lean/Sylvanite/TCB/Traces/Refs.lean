import Meta.Instrument
import Sylvanite.Spec.Traced.Passwords
import Sylvanite.TCB.Traces.SchemeShape
import Sylvanite.Gen.Pw.Refs
/-! The trace of the lookup of a reference. -/
open sylvanite_pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
instrument refs.lengths
