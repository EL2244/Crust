import Meta.Simulate
import Sylvanite.Spec.Traced.Final.Traced
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Spec.Traced.Final.Watch
import Sylvanite.Spec.Leak.Extra
/-! Simulators of the entry points of api.rs that validate a key, given a simulator of the validation. -/
open Aeneas Aeneas.Std sylvanite_core

simulate_given api.PublicKey.validate in api.Server.owns api.Server.releases api.Server.public_key
  api.Server.check_public_key api.expecting
