import Meta.Calls
import Sylvanite.Gen.Api
/-! BlindEvaluate of api.rs with its two comparisons and two computations as parameters. -/
open sylvanite_core
open_calls api.Server.damaged server.blind_evaluate api.Server.again api.Server.conclude in api.Server.blind_evaluate
